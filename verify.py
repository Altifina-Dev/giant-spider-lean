"""Rebuild the local Lean modules, audit the statements, and replay the proof environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = [f"GiantSpider/{part}.lean" for part in
           ("Basic", "Search", "Traversal", "Counting", "Sharpness", "Oriented")]
MODULES.extend(["GiantSpider.lean", "Audit.lean"])
CONFIG = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd, env):
    proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.buffer.write(proc.stdout)
    sys.stdout.buffer.flush()
    proc.check_returncode()
    return proc.stdout.decode("utf-8").replace("\r\n", "\n").strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--leanchecker", default="leanchecker")
    parser.add_argument("--work", type=Path, help="Parent for a new temporary build directory")
    parser.add_argument("--receipt", type=Path, help="New file for a successful verification receipt")
    args = parser.parse_args()
    version = run([args.lean, "--version"], ROOT, os.environ)
    pinned = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    if f"version {pinned}," not in version:
        raise ValueError(f"Expected Lean {pinned}, found {version}")
    contents = {f: (ROOT / f).read_bytes() for f in MODULES + CONFIG}
    if set(MODULES) != {p.relative_to(ROOT).as_posix() for p in
                        [*ROOT.glob("*.lean"), *ROOT.glob("GiantSpider/**/*.lean")]}:
        raise ValueError("Unexpected local module inventory")
    imports = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    deps = [p for p in imports if not (p / "GiantSpider.olean").exists()
            and not (p / "GiantSpider").exists()]
    with tempfile.TemporaryDirectory(dir=args.work) as scratch:
        tmp = Path(scratch).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *deps])))
        env.setdefault("LEAN_NUM_THREADS", "2")
        (tmp / "lean-toolchain").write_bytes(contents["lean-toolchain"])
        for path in MODULES:
            source = tmp / path
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(contents[path])
            print(f"Checking {path}", flush=True)
            out = run([args.lean, "--root=.", "-DwarningAsError=true",
                       "-o", str(Path(path).with_suffix(".olean")), path], tmp, env)

        queries = re.findall(r"^#print axioms (\S+)$", contents["Audit.lean"].decode(), re.M)
        if len(set(queries)) != 10:
            raise ValueError("Unexpected number of axiom queries")
        axioms = {}
        for name in queries:
            match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", out)
            if not match:
                raise ValueError(f"No axiom report for {name}")
            used = {ax.strip() for ax in match.group(1).split(",")}
            if not used.issubset(AXIOMS):
                raise ValueError(f"Unexpected axiom for {name}: {used - AXIOMS}")
            axioms[name] = sorted(used)
        replay = run([args.leanchecker, "--fresh", "--verbose", "GiantSpider"], tmp, env)
        if "replaying GiantSpider with --fresh" not in replay:
            raise ValueError("Missing replay confirmation")

    if args.receipt:
        data = {
            "compiler": version,
            "source_sha256": {f: hashlib.sha256(b).hexdigest() for f, b in contents.items()},
            "fresh_local_build": MODULES,
            "warningAsError": True,
            "axioms": axioms,
            "leanchecker": replay,
            "exit_code": 0,
        }
        with args.receipt.open("x", encoding="utf-8", newline="\n") as f:
            json.dump(data, f, indent=2)
            f.write("\n")
    print("All checks passed.")


if __name__ == "__main__":
    main()
