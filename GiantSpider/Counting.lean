import GiantSpider.Search
import GiantSpider.Traversal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting arcs from the last vertices of the full paths. -/
namespace GiantSpider

variable {V : Type} [DecidableEq V] {G : V → Finset V}
  {S : Finset (List V)} {R P : List V} {k l : ℕ}

namespace Count

/-- Full paths whose last vertex points to v outside the path. -/
def feeds (G : V → Finset V) (S : Finset (List V)) (v : V) :=
  S.filter (fun p => v ∈ out G p \ p.toFinset)

private theorem few {v : V} {F : Finset (List V)} (hn : ¬ Spider G k l)
    (legs : ∀ q ∈ F, Leg G k v q)
    (disj : (F : Set (List V)).Pairwise (fun p q => Disjoint p.toFinset q.toFinset)) :
    F.card + 1 ≤ l := by
  by_contra! h
  obtain ⟨T, ht, hc⟩ := Finset.exists_subset_card_eq (show l ≤ F.card by omega)
  exact hn ⟨v, T, hc, fun q hq => legs q (ht hq), disj.mono (by exact ht)⟩

private theorem ready (paths : ∀ p ∈ S, Path G p ∧ p.length = k)
    (disj : (S : Set (List V)).Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (v : V) :
    (∀ p ∈ feeds G S v, Leg G k v p) ∧
    (feeds G S v : Set (List V)).Pairwise (fun p q => Disjoint p.toFinset q.toFinset) := by
  refine ⟨?_, disj.mono (by exact Finset.filter_subset _ _)⟩
  intro p h
  obtain ⟨hp, he⟩ := Finset.mem_filter.mp h
  obtain ⟨hstep, hnew⟩ := Finset.mem_sdiff.mp he
  obtain ⟨⟨hd, hc⟩, hlen⟩ := paths p hp
  refine ⟨hlen, List.nodup_append.mpr ⟨hd, by simp, ?_⟩,
    List.isChain_append.mpr ⟨hc, by simp, ?_⟩⟩
  · intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact fun hav => hnew (List.mem_toFinset.mpr (hav ▸ ha))
  · intro x hx y hy
    have hx' : p.getLast? = some x := hx
    have hy' : y = v := by simpa [eq_comm] using hy
    simpa [out, hx', hy'] using hstep

/-- A leg using just the short path and the root's own block can be
inserted alongside every path counted by feeds. -/
private theorem extra {v : V} {L : List V} (hn : ¬ Spider G k l) (hk : 0 < k)
    (paths : ∀ p ∈ S, Path G p ∧ p.length = k)
    (disj : (S : Set (List V)).Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (sep : ∀ q ∈ S, Disjoint R.toFinset q.toFinset)
    (hp : P ∈ S) (hv : v ∈ P.toFinset) (leg : Leg G k v L)
    (sub : L.toFinset ⊆ R.toFinset ∪ P.toFinset) :
    (feeds G S v).card + 2 ≤ l := by
  have hd : ∀ q ∈ feeds G S v, Disjoint L.toFinset q.toFinset := by
    intro q hq
    obtain ⟨hqS, hqv⟩ := Finset.mem_filter.mp hq
    have hne : P ≠ q := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hqv).2 hv
    exact Disjoint.mono_left sub (Finset.disjoint_union_left.mpr
      ⟨sep q hqS, disj hp hqS hne⟩)
  have hnew : L ∉ feeds G S v := by
    intro hL
    have ne := List.length_pos_iff.mp (leg.1.symm ▸ hk : 0 < L.length)
    have hm := List.mem_toFinset.mpr (List.getLast_mem ne)
    exact Finset.disjoint_left.mp (hd L hL) hm hm
  obtain ⟨legs, pair⟩ := ready paths disj v
  have h : (insert L (feeds G S v)).card + 1 ≤ l := by
    apply few (v := v) hn
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | h
      · exact leg
      · exact legs q h
    · rw [Finset.coe_insert]
      exact pair.insert fun q hq _ => ⟨hd q hq, (hd q hq).symm⟩
  rw [Finset.card_insert_of_notMem hnew] at h
  exact h

/-- Count the same arcs first at their heads, then at their tails. -/
private theorem double_count (inside : ∀ p ∈ S, out G p ⊆ seen S R) :
    (∑ v ∈ seen S R, (feeds G S v).card) +
    (∑ p ∈ S, (out G p ∩ p.toFinset).card) = ∑ p ∈ S, (out G p).card := by
  have eq (v : V) : (feeds G S v).card =
      ∑ p ∈ S, if v ∈ out G p \ p.toFinset then 1 else 0 := by
    rw [feeds, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [eq]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have sub : out G p \ p.toFinset ⊆ seen S R :=
    fun _ h => inside p hp (Finset.mem_sdiff.mp h).1
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub,
    ← Finset.card_eq_sum_ones, add_comm, Finset.card_inter_add_card_sdiff]

omit [DecidableEq V] in
private theorem out_degree (deg : ∀ v, k * l ≤ (G v).card) (h : 0 < P.length) :
    k * l ≤ (out G P).card := by
  simpa [out, List.getLast?_eq_some_getLast (List.length_pos_iff.mp h)] using
    deg (P.getLast (List.length_pos_iff.mp h))

private theorem internal (hg : Loopless G) (hp : Path G P) (h : 0 < P.length) :
    (out G P ∩ P.toFinset).card + 1 ≤ P.length := by
  have ne := List.length_pos_iff.mp h
  have lt : out G P ∩ P.toFinset ⊂ P.toFinset := by
    refine (Finset.ssubset_iff_of_subset Finset.inter_subset_right).mpr
      ⟨P.getLast ne, List.mem_toFinset.mpr (List.getLast_mem ne), fun hh => ?_⟩
    exact hg _ (by simpa [out, List.getLast?_eq_some_getLast ne] using (Finset.mem_inter.mp hh).1)
  simpa only [List.toFinset_card_of_nodup hp.1] using Nat.succ_le_of_lt (Finset.card_lt_card lt)

/-- Charge one unit for each full path and an extra length(R) units
when the last vertex of R can enter that path. -/
private theorem block (hg : Loopless G) (hn : ¬ Spider G k l) (hk : 0 < k)
    (paths : ∀ p ∈ S, Path G p ∧ p.length = k)
    (disj : (S : Set (List V)).Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (sep : ∀ q ∈ S, Disjoint R.toFinset q.toFinset)
    (hr : Path G R) (short : R.length < k) (hp : P ∈ S)
    (bound : ∀ v, (feeds G S v).card + 1 ≤ l) :
    (∑ v ∈ P.toFinset, (feeds G S v).card) + (out G P ∩ P.toFinset).card + 1 +
    (if (out G R ∩ P.toFinset).Nonempty then R.length else 0) ≤ k * l := by
  obtain ⟨path, len⟩ := paths P hp
  have ht : ∃ T : Finset V, T ⊆ P.toFinset ∧
      (if (out G R ∩ P.toFinset).Nonempty then R.length else 0) +
        (out G P ∩ P.toFinset).card + 1 ≤ k + T.card ∧
      ∀ v ∈ T, (feeds G S v).card + 2 ≤ l := by
    split
    · next hit =>
      obtain ⟨T, sub, cost, legs⟩ := traversal hg hr path (sep P hp) (len.symm ▸ short) hit
      rw [len] at cost legs
      refine ⟨T, sub, cost, fun v hv => ?_⟩
      obtain ⟨L, hl, hs⟩ := legs v hv
      exact extra hn hk paths disj sep hp (sub hv) hl hs
    · refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
      simpa [len] using internal hg path (by omega)
  obtain ⟨T, sub, cost, improve⟩ := ht
  have each (v : V) (_ : v ∈ P.toFinset) :
      (feeds G S v).card + 1 + (if v ∈ T then 1 else 0) ≤ l := by
    by_cases h : v ∈ T
    · rw [ite_eq_left h]
      exact improve v h
    · rw [ite_eq_right h, add_zero]
      exact bound v
  have agg := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub, ← Finset.card_eq_sum_ones,
    ← Finset.card_eq_sum_ones, Finset.sum_const, Nat.nsmul_eq_mul,
    List.toFinset_card_of_nodup path.1, len] at agg
  omega

/-- The nonempty remainder can enter at least l full paths. -/
private theorem reached (deg : ∀ v, k * l ≤ (G v).card)
    (paths : ∀ p ∈ S, Path G p ∧ p.length = k)
    (hr : Path G R) (short : R.length < k) (inside : out G R ⊆ seen S R)
    (ne : 0 < R.length) :
    l ≤ (S.filter fun p => (out G R ∩ p.toFinset).Nonempty).card := by
  let A := S.filter fun p => (out G R ∩ p.toFinset).Nonempty
  have sub : out G R ⊆ R.toFinset ∪ A.biUnion List.toFinset := by
    intro v hv
    rcases Finset.mem_union.mp (inside hv) with h | h
    · exact Finset.mem_union_left _ h
    obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp h
    have ha : p ∈ A :=
      Finset.mem_filter.mpr ⟨hp, v, Finset.mem_inter.mpr ⟨hv, hvp⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, ha, hvp⟩)
  have size : (A.biUnion List.toFinset).card ≤ A.card * k := by
    refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_const_nat ?_))
    intro p hp
    obtain ⟨path, len⟩ := paths p (Finset.mem_filter.mp hp).1
    exact (List.toFinset_card_of_nodup path.1).trans len
  have h := (out_degree deg ne).trans ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left size _)))
  rw [List.toFinset_card_of_nodup hr.1] at h
  change l ≤ A.card
  by_contra! hsmall
  have hmul := Nat.mul_le_mul_right k (show A.card + 1 ≤ l from hsmall)
  rw [Nat.add_mul, one_mul, Nat.mul_comm l k] at hmul
  omega

end Count

open Count in
/-- The digraph bound of the Giant Spider conjecture, also including k = 1. -/
theorem giant_spider [Fintype V] [Nonempty V] (G : V → Finset V) (hg : Loopless G)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (deg : ∀ v, k * l ≤ (G v).card) : Spider G k l := by
  by_contra hn
  obtain ⟨S, R, nonempty, hr, short, inside, disj, spec⟩ :=
    search G hk fun v => (Nat.le_mul_of_pos_right k hl).trans (deg v)
  have paths : ∀ p ∈ S, Path G p ∧ p.length = k :=
    fun p hp => ⟨(spec p hp).1, (spec p hp).2.1⟩
  have sep : ∀ p ∈ S, Disjoint R.toFinset p.toFinset := fun p hp => (spec p hp).2.2.1
  have bound (v : V) : (feeds G S v).card + 1 ≤ l :=
    few hn (ready paths disj v).1 (ready paths disj v).2
  -- Lower bound from the full paths, split according to the receiving vertex.
  have lower := Finset.sum_le_sum (s := S) (fun p hp =>
    out_degree (P := p) deg (by rw [(paths p hp).2]; exact hk))
  have hdis := (Finset.disjoint_biUnion_right _ _ _).mpr sep
  rw [Finset.sum_const, Nat.nsmul_eq_mul,
    ← double_count (R := R) (fun p hp => (spec p hp).2.2.2),
    seen, Finset.sum_union hdis, Finset.sum_biUnion disj] at lower
  -- Upper bounds from the disjoint blocks and from the short path.
  have blocks := Finset.sum_le_sum (s := S) (fun p hp =>
    block hg hn hk paths disj sep hr short hp bound)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.card_eq_sum_ones, ← Finset.sum_filter, Finset.sum_const,
    Nat.nsmul_eq_mul, Finset.sum_const, Nat.nsmul_eq_mul] at blocks
  have rest := Finset.sum_le_sum (s := R.toFinset) (fun v _ => bound v)
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, Finset.sum_const,
    Nat.nsmul_eq_mul, List.toFinset_card_of_nodup hr.1] at rest
  have pos := Finset.card_pos.mpr nonempty
  by_cases ne : 0 < R.length
  · have h := Nat.mul_le_mul_right R.length (reached deg paths hr short inside ne)
    rw [Nat.mul_comm l R.length] at h
    omega
  · have hz : R.length = 0 := by omega
    rw [hz, Nat.zero_mul] at rest
    omega

end GiantSpider
