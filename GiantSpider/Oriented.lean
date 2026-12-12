import GiantSpider.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Oriented counterexamples for two-edge legs

For d ≥ 5s and s ≥ 1 the construction has order 3(d+s) and every outdegree
is d. Each root has a set of at most d-s other vertices meeting every
two-edge leg into it. Choosing one such vertex per leg gives the bound.
-/

namespace GiantSpider
namespace NineParts

/-- At each index modulo three the three summands label parts A, B and C. -/
abbrev Vertex (d s : ℕ) := Fin 3 × (Fin (d - 2 * s) ⊕ Fin (2 * s) ⊕ Fin s)

def A (d s : ℕ) (i : Fin 3) : Finset (Vertex d s) :=
  Finset.univ.image fun a => (i, Sum.inl a)

def B (d s : ℕ) (i : Fin 3) : Finset (Vertex d s) :=
  Finset.univ.image fun b => (i, Sum.inr (Sum.inl b))

def C (d s : ℕ) (i : Fin 3) : Finset (Vertex d s) :=
  Finset.univ.image fun c => (i, Sum.inr (Sum.inr c))

/-- Each row specifies the whole set of outneighbors. -/
def graph (d s : ℕ) : Vertex d s → Finset (Vertex d s)
  | (i, .inl _) => A d s (i + 1) ∪ B d s i
  | (i, .inr (.inl _)) => A d s (i + 1) ∪ (C d s (i + 1) ∪ C d s (i + 2))
  | (i, .inr (.inr _)) => A d s (i + 1) ∪ B d s i

theorem oriented (d s : ℕ) : Oriented (graph d s) := by
  rintro ⟨i, a | b | c⟩ ⟨j, x | y | z⟩ <;>
    simp [graph, A, B, C] <;> decide +revert

theorem loopless (d s : ℕ) : Loopless (graph d s) :=
  fun x hx => oriented d s x x hx hx

variable {d s : ℕ}

theorem order (hd : 5 * s ≤ d) : Fintype.card (Vertex d s) = 3 * (d + s) := by
  simp only [Vertex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  omega

private theorem card_A (d s : ℕ) (i : Fin 3) : (A d s i).card = d - 2 * s := by
  unfold A
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

private theorem card_B (d s : ℕ) (i : Fin 3) : (B d s i).card = 2 * s := by
  unfold B
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

private theorem card_C (d s : ℕ) (i : Fin 3) : (C d s i).card = s := by
  unfold C
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

private theorem card_AB (hd : 5 * s ≤ d) (i : Fin 3) :
    (A d s (i + 1) ∪ B d s i).card = d := by
  have h : Disjoint (A d s (i + 1)) (B d s i) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j, a | b | c⟩ <;> simp [A, B]
  rw [Finset.card_union_of_disjoint h, card_A, card_B]
  omega

private theorem card_ACC (hd : 5 * s ≤ d) (i : Fin 3) :
    (A d s (i + 1) ∪ (C d s (i + 1) ∪ C d s (i + 2))).card = d := by
  have hc : Disjoint (C d s (i + 1)) (C d s (i + 2)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j, a | b | c⟩ <;> simp [C]
    decide +revert
  have ha : Disjoint (A d s (i + 1)) (C d s (i + 1) ∪ C d s (i + 2)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j, a | b | c⟩ <;> simp [A, C]
  rw [Finset.card_union_of_disjoint ha, Finset.card_union_of_disjoint hc,
    card_A, card_C, card_C]
  omega

theorem outdegree (hd : 5 * s ≤ d) (x : Vertex d s) : (graph d s x).card = d := by
  rcases x with ⟨i, a | b | c⟩
  · exact card_AB hd i
  · exact card_ACC hd i
  · exact card_AB hd i

/-- For B and C the cover is the set of inneighbors. For A we omit the
B-part of the inneighborhood, since a leg through it starts in the cover. -/
def cover (d s : ℕ) : Vertex d s → Finset (Vertex d s)
  | (i, .inl _) => A d s (i + 2) ∪ C d s (i + 2)
  | (i, .inr (.inl _)) => A d s i ∪ C d s i
  | (i, .inr (.inr _)) => B d s (i + 1) ∪ B d s (i + 2)

theorem root_not_mem (r : Vertex d s) : r ∉ cover d s r := by
  rcases r with ⟨i, a | b | c⟩ <;> simp [cover, A, B, C]
  decide +revert

theorem cover_card (hd : 5 * s ≤ d) (r : Vertex d s) : (cover d s r).card ≤ d - s := by
  rcases r with ⟨i, a | b | c⟩ <;> simp only [cover] <;>
    apply (Finset.card_union_le _ _).trans <;> simp only [card_A, card_B, card_C] <;> omega

private theorem into_A (i : Fin 3) (a : Fin (d - 2 * s)) (y : Vertex d s) :
    (i, Sum.inl a) ∈ graph d s y ↔
      y ∈ (A d s (i + 2) ∪ C d s (i + 2)) ∪ B d s (i + 2) := by
  rcases y with ⟨j, x | y | z⟩ <;> simp [graph, A, B, C] <;> decide +revert

private theorem into_B (i : Fin 3) (b : Fin (2 * s)) (x : Vertex d s) :
    (i, Sum.inr (Sum.inl b)) ∈ graph d s x ↔ x ∈ A d s i ∪ C d s i := by
  rcases x with ⟨j, x | y | z⟩ <;> simp [graph, A, B, C, eq_comm]

private theorem into_C (i : Fin 3) (c : Fin s) (y : Vertex d s) :
    (i, Sum.inr (Sum.inr c)) ∈ graph d s y ↔ y ∈ B d s (i + 1) ∪ B d s (i + 2) := by
  rcases y with ⟨j, x | y | z⟩ <;> simp [graph, A, B, C]
  decide +revert

/-- Both possible roles of a vertex count toward the same cover. -/
theorem hits_cover {x y r : Vertex d s} (hxy : y ∈ graph d s x) (hyr : r ∈ graph d s y) :
    x ∈ cover d s r ∨ y ∈ cover d s r := by
  rcases r with ⟨i, a | b | c⟩
  · rcases Finset.mem_union.mp ((into_A i a y).mp hyr) with hy | hy
    · exact Or.inr hy
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      exact Or.inl ((into_B (i + 2) b x).mp hxy)
  · exact Or.inr ((into_B i b y).mp hyr)
  · exact Or.inr ((into_C i c y).mp hyr)

private theorem leg_hits {r : Vertex d s} {p : List (Vertex d s)}
    (hp : Leg (graph d s) 2 r p) :
    ∃ v : ↥(cover d s r), v.val ∈ p.toFinset := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hp.1
  have harcs : y ∈ graph d s x ∧ r ∈ graph d s y := by simpa using hp.2.2
  rcases hits_cover harcs.1 harcs.2 with hx | hy
  · exact ⟨⟨x, hx⟩, by simp⟩
  · exact ⟨⟨y, hy⟩, by simp⟩

/-- Pick a point of the cover on each leg. Disjointness makes this map injective. -/
theorem leg_bound {l : ℕ} (hd : 5 * s ≤ d) (h : Spider (graph d s) 2 l) : l ≤ d - s := by
  obtain ⟨r, S, rfl, hlegs, hdis⟩ := h
  let f (p : S) : ↥(cover d s r) := (leg_hits (hlegs p.val p.property)).choose
  have hf (p : S) : (f p).val ∈ p.val.toFinset :=
    (leg_hits (hlegs p.val p.property)).choose_spec
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have dis := hdis p.property q.property (fun e => hne (Subtype.ext e))
    exact Finset.disjoint_left.mp dis (hf p) (by rw [hpq]; exact hf q)
  apply le_trans _ (cover_card hd r)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

end NineParts

open NineParts

/-- The full family has no spider with more than d-s two-edge legs at any root. -/
theorem oriented_counterexamples {d s : ℕ} (hs : 1 ≤ s) (hd : 5 * s ≤ d) :
    Nonempty (Vertex d s) ∧ Fintype.card (Vertex d s) = 3 * (d + s) ∧
    Oriented (graph d s) ∧ Loopless (graph d s) ∧
    (∀ x, (graph d s x).card = d) ∧
    (∀ l, Spider (graph d s) 2 l → l ≤ d - s) ∧ ¬ Spider (graph d s) 2 d := by
  have hpos : 0 < Fintype.card (Vertex d s) := by rw [order hd]; omega
  refine ⟨Fintype.card_pos_iff.mp hpos, order hd, oriented d s, loopless d s,
    outdegree hd, fun _ => leg_bound hd, ?_⟩
  intro h
  have := leg_bound hd h
  omega

/-- For every l ≥ 5, outdegree l fails to force l two-edge legs. -/
theorem oriented_failure {l : ℕ} (hl : 5 ≤ l) :
    Nonempty (Vertex l 1) ∧ Oriented (graph l 1) ∧
    (∀ x, (graph l 1 x).card = l) ∧ ¬ Spider (graph l 1) 2 l := by
  obtain ⟨hne, _, ho, _, hout, _, hno⟩ := oriented_counterexamples (s := 1) (by decide) hl
  exact ⟨hne, ho, hout, hno⟩

/-- The first instance of this family has eighteen vertices. -/
theorem oriented_eighteen :
    Fintype.card (Vertex 5 1) = 18 ∧ Oriented (graph 5 1) ∧ Loopless (graph 5 1) ∧
    (∀ x, (graph 5 1 x).card = 5) ∧ ¬ Spider (graph 5 1) 2 5 := by
  obtain ⟨_, hcard, ho, hloop, hout, _, hno⟩ :=
    oriented_counterexamples (d := 5) (s := 1) (by decide) (by decide)
  exact ⟨hcard, ho, hloop, hout, hno⟩

/-- With s = ⌊d/5⌋ the bound is ⌈4d/5⌉, written using natural division. -/
theorem oriented_proportional {d : ℕ} (hd : 5 ≤ d) :
    Nonempty (Vertex d (d / 5)) ∧ Oriented (graph d (d / 5)) ∧
    (∀ x, (graph d (d / 5) x).card = d) ∧
    (∀ l, Spider (graph d (d / 5)) 2 l → l ≤ (4 * d + 4) / 5) := by
  obtain ⟨hne, _, ho, _, hout, hbound, _⟩ :=
    oriented_counterexamples (d := d) (s := d / 5) (by omega) (by omega)
  refine ⟨hne, ho, hout, ?_⟩
  intro l hl
  have := hbound l hl
  omega

/-- The oriented half-degree conjecture is false. The threshold is ⌈k l / 2⌉. -/
theorem oriented_conjecture_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : V → Finset V)
      (k l : ℕ), 2 ≤ k → 1 ≤ l → Loopless G → Oriented G →
      (∀ x, (k * l + 1) / 2 ≤ (G x).card) → Spider G k l := by
  intro h
  obtain ⟨hne, ho, hout, hno⟩ := oriented_failure (l := 5) (by decide)
  let _ : Nonempty (Vertex 5 1) := hne
  apply hno
  apply h (Vertex 5 1) (graph 5 1) 2 5 (by decide) (by decide) (loopless 5 1) ho
  intro x
  rw [hout]

end GiantSpider
