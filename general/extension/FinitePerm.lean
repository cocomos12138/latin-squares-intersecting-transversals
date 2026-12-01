import LatinCert

namespace LatinCert

/-- A duplicate-free subcollection of the same finite size exhausts its target. -/
theorem perm_of_subset_length {xs ys : List Nat}
    (nd : xs.Nodup) (sub : xs ⊆ ys) (len : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    exact List.Perm.of_eq (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x xs ih =>
    have hx := sub (List.mem_cons_self ..)
    obtain ⟨notmem, nd⟩ := List.nodup_cons.mp nd
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨hx, ih nd ?_ ?_⟩
    · intro a ha
      have ne : a ≠ x := fun e => notmem (e ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ ha))
    · rw [List.length_erase_of_mem hx, ← len]
      simp

theorem labels_range (n : Nat) : labels n = List.range n := by
  apply List.ext_getElem
  · simp [labels, indices]
  · intros
    simp [labels, indices]

theorem perm_of_injective {n : Nat} (f : Fin n → Nat) (bound : ∀ i, f i < n)
    (inj : ∀ i j, f i = f j → i = j) : ((indices n).map f).Perm (labels n) := by
  rw [labels_range]
  apply perm_of_subset_length
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    simp only [indices, List.getElem_map, List.getElem_finRange] at eq
    have h := congrArg Fin.val (inj _ _ eq)
    exact (Nat.ne_of_lt hij) h
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (bound i)
  · simp [indices]

theorem perm_of_surjective {n : Nat} (f : Fin n → Nat)
    (onto : ∀ j : Fin n, ∃ i, f i = j.val) : ((indices n).map f).Perm (labels n) := by
  rw [labels_range]
  apply List.Perm.symm
  apply perm_of_subset_length List.nodup_range
  · intro a ha
    obtain ⟨i, hi⟩ := onto ⟨a, List.mem_range.mp ha⟩
    apply List.mem_map.mpr
    exact ⟨i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  · simp [indices]

end LatinCert
