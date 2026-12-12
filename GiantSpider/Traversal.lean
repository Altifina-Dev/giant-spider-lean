import GiantSpider.Basic

/-!
A short stack can enter a block at any vertex it reaches. Traversing the
rest of the block and returning to its unused prefix if possible visits
all outneighbors of the block end inside that block. If the block has
`k` vertices, every vertex after the first `k` on the combined path
can serve as the root of an extra leg.
-/
namespace GiantSpider

variable {V : Type}

/-- Start at the first member of `S` in the prefix `A`, or take the empty suffix
if no such member exists. Every vertex skipped is outside `S`. -/
private theorem returnSuffix (A : List V) (S : Finset V) :
    ∃ C : List V, C.IsSuffix A ∧ (∀ y ∈ C.head?, y ∈ S) ∧
      ∀ y ∈ A, y ∈ S → y ∈ C := by
  induction A with
  | nil => exact ⟨[], List.suffix_rfl, by simp, by simp⟩
  | cons a A ih =>
    by_cases ha : a ∈ S
    · exact ⟨a :: A, List.suffix_rfl, by simpa using ha, fun _ hy _ => hy⟩
    obtain ⟨C, hC, hfirst, hcover⟩ := ih
    refine ⟨C, hC.trans (List.suffix_cons a A), hfirst, ?_⟩
    intro y hy hs
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact (ha hs).elim
    exact hcover y hy' hs

variable [DecidableEq V] {G : V → Finset V} {R P : List V}

/-- The suffix `D` of the block starts at the entry vertex. Follow `D` to
its end, then take the return suffix of `A`. Counting the end itself gives
one more vertex than the number of internal outneighbors. -/
private theorem blockOrder {A D : List V} (hg : Loopless G)
    (hp : Path G (A ++ D)) (hne : D ≠ []) :
    ∃ Q : List V, Q ⊆ A ++ D ∧ Q.head? = D.head? ∧ Path G Q ∧
      (out G (A ++ D) ∩ (A ++ D).toFinset).card + 1 ≤ Q.length := by
  let e := D.getLast hne
  have he : D.getLast? = some e := List.getLast?_eq_getLast_of_ne_nil hne
  have hout : out G (A ++ D) = G e := by
    simp only [out, List.getLast?_append_of_ne_nil A hne, he]
  obtain ⟨C, hC, hfirst, hcover⟩ := returnSuffix A (G e)
  refine ⟨D ++ C, ?_, List.head?_append_of_ne_nil D hne, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact List.mem_append_right A h
    exact List.mem_append_left D (hC.subset h)
  · obtain ⟨ha, hd, hdis⟩ := List.nodup_append.mp hp.1
    exact List.nodup_append.mpr ⟨hd, ha.sublist hC.sublist,
      fun u hu v hv => (hdis v (hC.subset hv) u hu).symm⟩
  · apply hp.2.right_of_append.append (hp.2.left_of_append.suffix hC)
    intro x hx y hy
    have hex : e = x := Option.some.inj (he.symm.trans hx)
    exact hex ▸ hfirst y hy
  · rw [hout]
    have hn : e ∉ G e ∩ (A ++ D).toFinset := fun h => hg e (Finset.mem_inter.mp h).1
    rw [← Finset.card_insert_of_notMem hn]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le (D ++ C))
    intro y hy
    apply List.mem_toFinset.mpr
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact List.mem_append_left C (List.getLast_mem hne)
    obtain ⟨hs, hp'⟩ := Finset.mem_inter.mp hy'
    rcases List.mem_append.mp (List.mem_toFinset.mp hp') with h | h
    · exact List.mem_append_right D (hcover y h hs)
    exact List.mem_append_left C h

omit [DecidableEq V] in
/-- Keep the `k` vertices immediately preceding the chosen root. -/
private theorem legOfDrop {W : List V} {v : V} {k : ℕ} (hw : Path G W)
    (hv : v ∈ W.drop k) : ∃ L, Leg G k v L ∧ L ⊆ W := by
  have hk : k ≤ W.length := by
    by_contra! h
    rw [List.drop_eq_nil_of_le h.le] at hv
    exact List.not_mem_nil hv
  obtain ⟨B, C, hsplit⟩ := List.append_of_mem hv
  -- The prefix before `v` has length `k + B.length`. Drop its first `B.length` vertices.
  let A := W.take k ++ B
  have hlen : A.length = k + B.length := by
    simp only [A, List.length_append, List.length_take_of_le hk]
  have hW : W = (A ++ [v]) ++ C := by
    calc
      W = W.take k ++ W.drop k := (List.take_append_drop k W).symm
      _ = (A ++ [v]) ++ C := by simp only [hsplit, A, List.append_assoc, List.singleton_append]
  have hprefix : Path G (A ++ [v]) := by
    have h : Path G ((A ++ [v]) ++ C) := hW ▸ hw
    exact ⟨h.1.of_append_left, h.2.left_of_append⟩
  have hleg : Path G (A.drop B.length ++ [v]) := by
    rw [← List.drop_append_of_le_length (show B.length ≤ A.length by omega)]
    exact ⟨hprefix.1.sublist (List.drop_sublist _ _), hprefix.2.drop _⟩
  refine ⟨A.drop B.length, ⟨?_, hleg⟩, ?_⟩
  · rw [List.length_drop, hlen, Nat.add_sub_cancel]
  intro y hy
  rw [hW]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_drop hy))

/-- The extra roots `T` all lie in the entered block. The leg for any one of
them uses only the stack and that block, so it avoids all other blocks. -/
theorem traversal (hg : Loopless G) (hr : Path G R) (hp : Path G P)
    (hd : Disjoint R.toFinset P.toFinset) (hlt : R.length < P.length)
    (hit : (out G R ∩ P.toFinset).Nonempty) :
    ∃ T : Finset V, T ⊆ P.toFinset ∧
      R.length + (out G P ∩ P.toFinset).card + 1 ≤ P.length + T.card ∧
      ∀ v ∈ T, ∃ L, Leg G P.length v L ∧ L.toFinset ⊆ R.toFinset ∪ P.toFinset := by
  obtain ⟨x, hx⟩ := hit
  obtain ⟨hxR, hxP⟩ := Finset.mem_inter.mp hx
  obtain ⟨A, B, rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hxP)
  obtain ⟨Q, hsub, hhead, hq, hsize⟩ := blockOrder hg hp (List.cons_ne_nil x B)
  have hw : Path G (R ++ Q) := by
    constructor
    · refine List.nodup_append.mpr ⟨hr.1, hq.1, ?_⟩
      intro u hu v hv huv
      subst v
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (hsub hv))
    · apply hr.2.append hq.2
      intro u hu v hv
      have hxv : x = v := Option.some.inj (hhead.symm.trans hv)
      subst v
      simpa only [out, Option.mem_def.mp hu] using hxR
  -- Since the stack is shorter than the block, dropping `k` leaves only block vertices.
  let k := (A ++ x :: B).length
  refine ⟨((R ++ Q).drop k).toFinset, ?_, ?_, ?_⟩
  · intro y hy
    have hmem := List.mem_toFinset.mp hy
    rw [List.drop_append, List.drop_eq_nil_of_le hlt.le, List.nil_append] at hmem
    exact List.mem_toFinset.mpr (hsub (List.mem_of_mem_drop hmem))
  · rw [List.toFinset_card_of_nodup (hw.1.sublist (List.drop_sublist k _)),
      List.length_drop, List.length_append (as := R) (bs := Q)]
    unfold k
    omega
  · intro v hv
    obtain ⟨L, hleg, hL⟩ := legOfDrop hw (List.mem_toFinset.mp hv)
    refine ⟨L, hleg, ?_⟩
    intro y hy
    apply Finset.mem_union.mpr
    rcases List.mem_append.mp (hL (List.mem_toFinset.mp hy)) with h | h
    · exact Or.inl (List.mem_toFinset.mpr h)
    exact Or.inr (List.mem_toFinset.mpr (hsub h))

end GiantSpider
