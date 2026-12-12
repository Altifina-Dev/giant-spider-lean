import GiantSpider.Basic

/-!
The stack search gives a nonempty family of disjoint blocks and a short
residual path. At termination all their last vertices send every arc into
the seen set. We prove that the two moves preserve this property for
recorded blocks, then run the search by induction on a decreasing weight.
-/

namespace GiantSpider

variable {V : Type} [DecidableEq V]

/-- The recorded blocks S and the current stack R partition the seen set.
Only the recorded blocks must have their final outneighbors in that set. -/
private structure Packing (G : V → Finset V) (k : ℕ)
    (S : Finset (List V)) (R : List V) : Prop where
  visited : (seen S R).Nonempty
  stack : Path G R
  pairwise : (S : Set (List V)).Pairwise (fun p q => Disjoint p.toFinset q.toFinset)
  blocks : ∀ P ∈ S, Path G P ∧ P.length = k ∧ Disjoint R.toFinset P.toFinset ∧
    out G P ⊆ seen S R

variable {G : V → Finset V} {k : ℕ} {S : Finset (List V)} {R : List V}

private theorem seen_push (S : Finset (List V)) (R : List V) (x : V) :
    seen S (R ++ [x]) = insert x (seen S R) := by
  simp [seen, Finset.insert_union]

/-- A new vertex extends the stack and belongs to none of the blocks. -/
private theorem Packing.push (h : Packing G k S R) {x : V}
    (edge : x ∈ out G R) (fresh : x ∉ seen S R) : Packing G k S (R ++ [x]) := by
  have grow : seen S R ⊆ seen S (R ++ [x]) := by
    rw [seen_push]
    exact Finset.subset_insert _ _
  refine ⟨h.visited.mono grow, ⟨?_, ?_⟩, h.pairwise, ?_⟩
  · refine List.nodup_append.mpr ⟨h.stack.1, by simp, ?_⟩
    intro a ha b hb
    obtain rfl : b = x := by simpa using hb
    exact fun e => fresh (Finset.mem_union_left _ (List.mem_toFinset.mpr (e ▸ ha)))
  · refine h.stack.2.append (by simp) ?_
    intro a ha b hb
    obtain rfl : x = b := by simpa using hb
    change R.getLast? = some a at ha
    simpa [out, ha] using edge
  · intro P hP
    obtain ⟨path, len, disj, closed⟩ := h.blocks P hP
    refine ⟨path, len, ?_, Finset.Subset.trans closed grow⟩
    rw [List.toFinset_append, Finset.disjoint_union_left]
    refine ⟨disj, ?_⟩
    have hx : x ∉ P.toFinset :=
      fun hx => fresh (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, hP, hx⟩))
    simpa using hx

private theorem seen_pop (S : Finset (List V)) (A B : List V) :
    seen (insert B S) A = seen S (A ++ B) := by
  rw [seen, seen, Finset.biUnion_insert, List.toFinset_append, Finset.union_assoc]

/-- When the stack cannot grow, its final block can be recorded.
The set of seen vertices stays the same, preserving all earlier closures. -/
private theorem Packing.pop {A B : List V} (h : Packing G k S (A ++ B))
    (stuck : out G (A ++ B) ⊆ seen S (A ++ B)) (hk : 0 < k) (len : B.length = k) :
    Packing G k (insert B S) A := by
  obtain ⟨nodupA, nodupB, sep⟩ := List.nodup_append.mp h.stack.1
  have apart (P : List V) (hP : P ∈ S) :
      Disjoint A.toFinset P.toFinset ∧ Disjoint B.toFinset P.toFinset := by
    rw [← Finset.disjoint_union_left, ← List.toFinset_append]
    exact (h.blocks P hP).2.2.1
  refine ⟨by rw [seen_pop]; exact h.visited, ⟨nodupA, h.stack.2.left_of_append⟩, ?_, ?_⟩
  · intro P hP Q hQ ne
    rcases Finset.mem_insert.mp hP with hp | hp <;>
      rcases Finset.mem_insert.mp hQ with hq | hq
    · exact (ne (hp.trans hq.symm)).elim
    · exact hp.symm ▸ (apart Q hq).2
    · exact hq.symm ▸ (apart P hp).2.symm
    · exact h.pairwise hp hq ne
  · intro P hP
    rw [seen_pop]
    rcases Finset.mem_insert.mp hP with rfl | hP
    · refine ⟨⟨nodupB, h.stack.2.right_of_append⟩, len, ?_, ?_⟩
      · simpa only [Finset.disjoint_iff_ne, List.mem_toFinset] using sep
      · have nonempty : P ≠ [] := List.ne_nil_of_length_pos (by omega)
        simpa only [out, List.getLast?_append_of_ne_nil A nonempty] using stuck
    · obtain ⟨path, length, _, closed⟩ := h.blocks P hP
      exact ⟨path, length, (apart P hP).1, closed⟩

/-- A push reduces the weight by one. Recording a block reduces it by k. -/
private def weight [Fintype V] (S : Finset (List V)) (R : List V) : ℕ :=
  2 * (Fintype.card V - (seen S R).card) + R.length

private theorem terminal [Fintype V] (hk : 0 < k) (start : Packing G k S R) :
    ∃ (T : Finset (List V)) (A : List V), Packing G k T A ∧ A.length < k ∧
      out G A ⊆ seen T A := by
  generalize hw : weight S R = n
  induction n using Nat.strong_induction_on generalizing S R with
  | h n ih =>
    by_cases stuck : out G R ⊆ seen S R
    · by_cases short : R.length < k
      · exact ⟨S, R, start, short, stuck⟩
      let A := R.take (R.length - k)
      let B := R.drop (R.length - k)
      have split : A ++ B = R := List.take_append_drop _ R
      have len : B.length = k := by
        simp only [B, List.length_drop]
        omega
      have next : Packing G k S (A ++ B) := split.symm ▸ start
      have closed : out G (A ++ B) ⊆ seen S (A ++ B) := by rw [split]; exact stuck
      refine ih (weight (insert B S) A) ?_ (next.pop closed hk len) rfl
      have lengths := congrArg List.length split
      rw [List.length_append] at lengths
      rw [← hw, weight, weight, seen_pop, split]
      omega
    · obtain ⟨x, edge, fresh⟩ := Finset.not_subset.mp stuck
      refine ih (weight S (R ++ [x])) ?_ (start.push edge fresh) rfl
      have bound := Finset.card_le_univ (insert x (seen S R))
      rw [Finset.card_insert_of_notMem fresh] at bound
      rw [← hw, weight, weight, seen_push, Finset.card_insert_of_notMem fresh,
        List.length_append, List.length_singleton]
      omega

/-- The terminal stack has fewer than k vertices. With at least k outneighbors
at each vertex there must have been at least one removal. -/
theorem search [Fintype V] [Nonempty V] (G : V → Finset V) {k : ℕ}
    (hk : 0 < k) (deg : ∀ v, k ≤ (G v).card) :
    ∃ (S : Finset (List V)) (R : List V), S.Nonempty ∧ Path G R ∧ R.length < k ∧
      out G R ⊆ seen S R ∧
      (S : Set (List V)).Pairwise (fun p q => Disjoint p.toFinset q.toFinset) ∧
      ∀ P ∈ S, Path G P ∧ P.length = k ∧ Disjoint R.toFinset P.toFinset ∧
        out G P ⊆ seen S R := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have initial : Packing G k ∅ [x] :=
    ⟨by simp [seen], by simp [Path], by simp, by simp⟩
  obtain ⟨S, R, h, short, stuck⟩ := terminal hk initial
  refine ⟨S, R, ?_, h.stack, short, stuck, h.pairwise, h.blocks⟩
  by_contra noBlock
  have only : seen S R = R.toFinset := by
    simp [seen, Finset.not_nonempty_iff_eq_empty.mp noBlock]
  have nonempty : R ≠ [] := by
    have visited := h.visited
    rw [only] at visited
    intro empty
    simp [empty] at visited
  rw [only, out, List.getLast?_eq_getLast_of_ne_nil nonempty] at stuck
  exact short.not_ge ((deg _).trans ((Finset.card_le_card stuck).trans R.toFinset_card_le))

end GiantSpider
