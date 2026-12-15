# Minimum outdegree and giant spiders

Frederic Folz · [Altifina Discovery Lab](https://altifina.com/research)

- **[Giant spiders with long legs in oriented graphs](manuscript/long_legged_spiders.pdf)** · 33 pages · 15 December 2026 · [LaTeX source](manuscript/long_legged_spiders.tex)
- **[Minimum outdegree and giant spiders](manuscript/giant_spider.pdf)** · 4 pages · 12 December 2026 · [Lean 4 proofs](GiantSpider.lean) · [Verification receipt](verification.json)

A giant spider consists of $\ell$ directed paths, each exactly $k$ edges long. All the paths end at the same vertex, called the root. They share no other vertices. We seek a spider at some root, with no vertex prescribed in advance.

The two parts of [Hons et al., Conjecture 1.7](https://arxiv.org/pdf/2504.20616v2#page=4) have different answers.

- **Digraphs.** For every $k,\ell\ge 1$, minimum outdegree at least $k\ell$ forces such a spider in every nonempty finite loopless simple digraph. Opposite arcs are allowed. The bound is sharp because the complete bidirected graph on $k\ell$ vertices is one vertex too small.
- **Oriented graphs.** When opposite arcs are forbidden, the proposed bound $\lceil k\ell/2\rceil$ fails for $k=2$ and every $\ell\ge 5$. In the 18-vertex example, every vertex has five outneighbours, yet no root can support five two-edge legs.

## What happens for long legs?

The [paper on long legs](manuscript/long_legged_spiders.pdf) proves that the proposed bound is sharp for all sufficiently large $k$, **uniformly in the number of legs**. There is an absolute integer $K$ such that for every $k\ge K$ and every $\ell\ge 1$, each nonempty finite oriented graph of minimum outdegree at least $\lceil k\ell/2\rceil$ contains the spider. The paper gives no numerical value of $K$. Whether the same bound holds for every $k\ge 3$ remains open.

The proof asks how widely a short walk can spread its visits. One part of the argument uses bounds on those visits to grow disjoint paths. Another identifies a configuration on about $k\ell$ vertices and shows how to find the last few vertices needed to finish the legs. Pages 1–4 give the proof strategy.

This result has no Lean formalization in this repository. The Lean proofs and [immutable release v0.1.0](https://github.com/Altifina-Dev/giant-spider-lean/releases/tag/v0.1.0) cover the four-page paper.

## Follow the Lean proofs

The [definitions](GiantSpider/Basic.lean) represent a graph by its outneighbour sets. Each leg stores the $k$ vertices before its root. Appending the root must give a simple directed path.

| Step | Lean source |
|---|---|
| Grow a path and remove its final $k$ vertices when stuck, if that many remain | [Search](GiantSpider/Search.lean) |
| Use the remaining short path to find extra legs at distinct candidate roots | [Traversal](GiantSpider/Traversal.lean) |
| Count the arcs from the block ends to prove `giant_spider` | [Counting](GiantSpider/Counting.lean) |
| Count the vertices a spider needs and prove `sharpness` | [Sharpness](GiantSpider/Sharpness.lean) |
| Construct the oriented family and prove `oriented_conjecture_false` | [Oriented](GiantSpider/Oriented.lean) |

For integers $s\ge 1$ and $d\ge 5s$, `GiantSpider.oriented_counterexamples` constructs an oriented graph on $3(d+s)$ vertices, all of outdegree $d$. For each root there is a set of at most $d-s$ other vertices meeting every two-edge path into that root. The legs of a spider must use different vertices of this set. Taking $d=5$ and $s=1$ gives `GiantSpider.oriented_eighteen`.

## Verify with Lean

With Lean 4.34.1 and Lake installed, run these commands from the repository root. The [Lake manifest](lake-manifest.json) pins mathlib and its dependencies.

```sh
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Card Mathlib.Data.List.Chain Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Fintype.Fin Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sum
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh --verbose GiantSpider
```

[Audit.lean](Audit.lean) prints the definitions, theorem statements and axiom dependencies. All ten audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The last command replays the library and its imports in a fresh Lean kernel environment.

For a separate rebuild with warnings treated as errors, use Python 3.10 or later after installing the dependencies.

```sh
lake env python verify.py --receipt rerun.json
```

[The verification script](verify.py) rebuilds the project in a temporary directory, checks the axiom lists and runs the kernel replay. It writes compiler details, input hashes and results to a new file. The [original receipt](verification.json) records the check for this version.

## Research context

The proofs, exposition and Lean formalization were developed with OpenAI GPT-6 under human guidance at Altifina Discovery Lab. Earlier work on the directed path bound in Appendix A of the paper on long legs also involved Anthropic Claude, whose version is unrecorded. Both manuscripts have undergone internal review. Independent human specialist review is pending.
