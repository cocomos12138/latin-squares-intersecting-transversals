import WitnessCells

namespace LatinExtension.Tracks

def orderLine (b : Nat) : Line := ⟨2*b+64,16,0⟩

private theorem order_val (b u : Nat) : (orderLine b).val u 0 = Family.order b u := by
  simp [orderLine, Line.val, Family.order, Nat.mul_add]
  omega

/-- The three projected progressions must be permutations, and every symbol
    must agree with the cell of the very same Latin square. -/
def Valid (b : Nat) (g : List Piece) : Prop :=
  Cert (orderLine b) (g.map Piece.track) ∧ g.all (cellOK b) = true

instance (b : Nat) (g : List Piece) : Decidable (Valid b g) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem valid_coordinates {b : Nat} {g : List Piece} (ok : Valid b g) (u : Nat) :
    Coordinates (Family.square b u) u (g.map Piece.track) := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact cellOK_sound (List.all_eq_true.mp ok.2 p hp) u

/-- Distinct columns selected in each row by two certified transversals
    exclude every possible common entry at every order in this family. -/
theorem fromPieces (b u : Nat) (g₀ : List Piece) (gs : List (List Piece))
    (member : g₀ ∈ gs) (valid : ∀ g ∈ gs, Valid b g)
    (miss : covered (g₀.map Piece.track) (gs.map (List.map Piece.track))) :
    LatinCert.NoPinned (Family.square b u) := by
  apply noPinned_of_covered u (order_val b u) _ _ _ (List.mem_map.mpr ⟨_,member,rfl⟩) _ _ miss
  · intro t ht
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
    exact (valid g hg).1
  · intro t ht
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
    exact valid_coordinates (valid g hg) u

end LatinExtension.Tracks
