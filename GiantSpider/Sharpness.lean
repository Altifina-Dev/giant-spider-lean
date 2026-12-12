import GiantSpider.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GiantSpider

/-- Count the distinct vertices on the legs and then add the root. -/
theorem spider_order {V : Type} [DecidableEq V] [Fintype V] {G : V → Finset V}
    {k l : ℕ} (h : Spider G k l) : k * l + 1 ≤ Fintype.card V := by
  obtain ⟨r, S, size, legs, disj⟩ := h
  have fresh : r ∉ S.biUnion List.toFinset := by
    intro hr
    obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hr
    have nd := List.nodup_append.mp (legs p hp).2.1
    exact nd.2.2 r (List.mem_toFinset.mp hrp) r (by simp) rfl
  have each (p : List V) (hp : p ∈ S) : p.toFinset.card = k :=
    (List.toFinset_card_of_nodup (List.nodup_append.mp (legs p hp).2.1).1).trans
      (legs p hp).1
  have total := Finset.card_le_univ (insert r (S.biUnion List.toFinset))
  rw [Finset.card_insert_of_notMem fresh, Finset.card_biUnion disj,
    Finset.sum_const_nat each, size, Nat.mul_comm l k] at total
  exact total

/-- The complete bidirected graph on k*l vertices witnesses sharpness. -/
theorem sharpness (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    Nonempty (Fin (k * l)) ∧ ∃ G : Fin (k * l) → Finset (Fin (k * l)),
      Loopless G ∧ (∀ v, (G v).card = k * l - 1) ∧ ¬ Spider G k l := by
  refine ⟨⟨⟨0, Nat.mul_pos hk hl⟩⟩, fun x => Finset.univ.erase x,
    fun x => Finset.notMem_erase x _, ?_, ?_⟩
  · intro v
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · intro h
    have lower := spider_order h
    rw [Fintype.card_fin] at lower
    omega

end GiantSpider
