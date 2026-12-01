import FamilySquare

namespace LatinExtension.Family

/-- The eight progressions contain all even orders above the finite certificates. -/
theorem coversLarge (n : Nat) (hn : 102 ≤ n) (he : n % 2 = 0) :
    ∃ b u : Nat, Supported b ∧ order b u = n := by
  have residues : n%16 = 0 ∨ n%16 = 2 ∨ n%16 = 4 ∨ n%16 = 6 ∨
      n%16 = 8 ∨ n%16 = 10 ∨ n%16 = 12 ∨ n%16 = 14 := by omega
  rcases residues with h | h | h | h | h | h | h | h
  · exact ⟨24, n/16-7, by simp [Supported], by unfold order; omega⟩
  · exact ⟨17, n/16-6, by simp [Supported], by unfold order; omega⟩
  · exact ⟨26, n/16-7, by simp [Supported], by unfold order; omega⟩
  · exact ⟨19, n/16-6, by simp [Supported], by unfold order; omega⟩
  · exact ⟨20, n/16-6, by simp [Supported], by unfold order; omega⟩
  · exact ⟨21, n/16-6, by simp [Supported], by unfold order; omega⟩
  · exact ⟨22, n/16-6, by simp [Supported], by unfold order; omega⟩
  · exact ⟨23, n/16-6, by simp [Supported], by unfold order; omega⟩

end LatinExtension.Family
