import BandLatin

/-! Bounds for the two digit patterns. The exceptional third row of an X
    band has a unique maximum at column offset three. -/
namespace LatinExtension.Intersection

def digitLower (z : Bool) (i : Fin 4) : Int :=
  if z then (#[0,0,-1,-2] : Array Int)[i.val]! else (#[0,0,-2,-2] : Array Int)[i.val]!

def digitPair (z : Bool) (i : Fin 4) : Int :=
  if z then (#[0,4,2,0] : Array Int)[i.val]! else (#[6,4,1,0] : Array Int)[i.val]!

private def sample (c : Nat) := if c < 10 then c else 12+c%4

private theorem digit_sample (z : Bool) (i : Fin 4) (c : Nat) :
    Bands.digit z i c = Bands.digit z i (sample c) := by
  unfold Bands.digit
  congr 1
  change (if z then c%4 else if c<10 then c else 10+c%2) =
    (if z then sample c%4 else if sample c<10 then sample c else 10+sample c%2)
  by_cases h : c < 10
  · simp [sample,h]
  · have hc : ¬ 12+c%4 < 10 := by omega
    cases z <;> simp [sample,h,hc] <;> omega

/-- Period-two tail and period-four band lookups used by the witness verifier. -/
theorem digit_tail (i : Fin 4) (c : Nat) (h : 10 ≤ c) :
    Bands.digit false i c = Bands.digit false i (10+c%2) := by
  unfold Bands.digit
  congr 1
  change (if c<10 then c else 10+c%2) =
    (if 10+c%2<10 then 10+c%2 else 10+(10+c%2)%2)
  have h₁ : ¬ c<10 := by omega
  have h₂ : ¬ 10+c%2<10 := by omega
  simp [h₁,h₂] <;> omega

theorem digit_z (i : Fin 4) (c : Nat) :
    Bands.digit true i c = Bands.digit true i (c%4) := by
  unfold Bands.digit
  congr 1
  change c%4 = (c%4)%4
  omega

private theorem sample_lt (c : Nat) : sample c < 16 := by unfold sample; split <;> omega

private theorem sample_three {c : Nat} (h : sample c = 3) : c = 3 := by
  unfold sample at h
  split at h <;> omega

private theorem lowerTable : ∀ (z : Bool) (i : Fin 4) (j : Fin 16),
    digitLower z i ≤ ((Bands.digit z i j.val).val : Int) - i.val := by decide

private theorem pairTable : ∀ (z : Bool) (i : Fin 4) (j k : Fin 16),
    (j.val = 3 → k.val ≠ 3) →
    ((Bands.digit z i j.val).val : Int)-i.val +
      (((Bands.digit z i k.val).val : Int)-i.val) ≤ digitPair z i := by decide

theorem digit_lower_bound (z : Bool) (i : Fin 4) (c : Nat) :
    digitLower z i ≤ ((Bands.digit z i c).val : Int) - i.val := by
  rw [digit_sample z i c]
  exact lowerTable z i ⟨_,sample_lt c⟩

theorem digit_pair_bound (z : Bool) (i : Fin 4) (c e : Nat) (hne : c ≠ e) :
    ((Bands.digit z i c).val : Int)-i.val +
      (((Bands.digit z i e).val : Int)-i.val) ≤ digitPair z i := by
  rw [digit_sample z i c, digit_sample z i e]
  exact pairTable z i ⟨_,sample_lt c⟩ ⟨_,sample_lt e⟩
    (fun hc he => hne ((sample_three hc).trans (sample_three he).symm))

/-- Subtracting a fixed shift and reducing modulo n permutes the residues. -/
theorem shifted_column_ne {n c e : Int} (shift : Int) (hc : 0 ≤ c) (hc' : c < n)
    (he : 0 ≤ e) (he' : e < n) (h : c ≠ e) :
    ((c-shift)%n).toNat ≠ ((e-shift)%n).toNat := by
  intro eq
  have hn : n ≠ 0 := by omega
  have eq' : (↑((c-shift)%n).toNat : Int) = ↑((e-shift)%n).toNat := congrArg (fun x : Nat => (x : Int)) eq
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ hn)] at eq'
  have a : c-shift+shift = c := by omega
  have b : e-shift+shift = e := by omega
  have eq'' : c%n = e%n := by
    conv => lhs; rw [← a, Int.add_emod, eq']
    rw [← Int.add_emod, b]
  rw [Int.emod_eq_of_lt hc hc', Int.emod_eq_of_lt he he'] at eq''
  exact h eq''

end LatinExtension.Intersection
