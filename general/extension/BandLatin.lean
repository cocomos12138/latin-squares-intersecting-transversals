import Std

/-! Universal Latin row and column lemmas for the four-row X and Z digit patterns. -/
namespace LatinExtension.Bands

private def key (useZ : Bool) (c : Nat) : Nat :=
  if useZ then c % 4 else if c < 10 then c else 10 + c % 2

private def word (useZ : Bool) (i : Fin 4) : Array (Fin 4) :=
  if useZ then (#[
    #[0,0,0,0], #[1,2,2,3], #[2,3,1,2], #[3,1,3,1]
  ] : Array (Array (Fin 4)))[i.val]!
  else (#[
    #[0,3,0,0,1,3,0,0,3,0,0,2], #[1,2,2,2,3,1,2,3,1,3,1,3],
    #[2,0,1,3,0,0,1,2,0,1,2,0], #[3,1,3,1,2,2,3,1,2,2,3,1]
  ] : Array (Array (Fin 4)))[i.val]!

def digit (useZ : Bool) (i : Fin 4) (c : Nat) : Fin 4 :=
  (word useZ i)[key useZ c]!

private def prev (n z d : Nat) : Nat :=
  if z < d then z + n - d else z - d

private def sample (z : Nat) := if z < 13 then z else 16 + z % 4

private theorem prev_key (useZ : Bool) (n z d : Nat) (hn : 16 ≤ n)
    (hd : d < 4) (he : n % 2 = 0)
    (hq : useZ = true → n % 4 = 0) :
    key useZ (prev n z d) = key useZ (prev 32 (sample z) d) := by
  by_cases h : z < d
  · have hsmall : z < 13 := by omega
    have hleft : ¬ z+n-d < 10 := by omega
    have hright : ¬ z+32-d < 10 := by omega
    cases useZ
    · simp [key, prev, sample, h, hsmall, hleft, hright]
      omega
    · have := hq rfl
      simp [key, prev, sample, h, hsmall]
      omega
  · by_cases hsmall : z < 13
    · simp [key, prev, sample, h, hsmall]
    · have ha : ¬ 16 + z % 4 < d := by omega
      have hb : ¬ 16 + z % 4 - d < 10 := by omega
      have hc : ¬ z-d < 10 := by omega
      cases useZ <;> simp [key, prev, sample, h, hsmall, ha, hb, hc] <;> omega

private theorem sample_lt (z : Nat) : sample z < 32 := by
  unfold sample
  split <;> omega

private def PreimageDigit (useZ : Bool) (n z : Nat) (i d : Fin 4) : Prop :=
  digit useZ i (prev n z d.val) = d

private instance (useZ : Bool) (n z : Nat) (i d : Fin 4) :
    Decidable (PreimageDigit useZ n z i d) := inferInstanceAs (Decidable (_ = _))

private def sampleDigit (useZ : Bool) (z : Fin 32) (i : Fin 4) : Fin 4 :=
  if PreimageDigit useZ 32 z.val i 0 then 0
  else if PreimageDigit useZ 32 z.val i 1 then 1
  else if PreimageDigit useZ 32 z.val i 2 then 2
  else 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem finite_digits :
    ∀ (useZ : Bool) (z : Fin 32) (i : Fin 4),
      PreimageDigit useZ 32 z.val i (sampleDigit useZ z i) ∧
        ∀ e : Fin 4, PreimageDigit useZ 32 z.val i e → e = sampleDigit useZ z i := by
  intro useZ
  cases useZ <;> decide

private theorem modular_prev (n z d c : Nat) (hn : 16 ≤ n)
    (hz : z < n) (hd : d < 4) (hc : c < n) :
    (c+d) % n = z ↔ c = prev n z d := by
  unfold prev
  by_cases h : c+d < n
  · rw [Nat.mod_eq_of_lt h]
    split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ c+d)]
    rw [Nat.mod_eq_of_lt (by omega : c+d-n < n)]
    split <;> omega

/-- Every symbol has exactly one column in each of the four band rows. -/
theorem uniqueColumn (useZ : Bool) {n : Nat} (hn : 16 ≤ n) (he : n % 2 = 0)
    (hq : useZ = true → n % 4 = 0) (i : Fin 4) (z : Fin n) :
    ∃ c : Fin n, (c.val + (digit useZ i c.val).val) % n = z.val ∧
      ∀ c' : Fin n, (c'.val + (digit useZ i c'.val).val) % n = z.val → c' = c := by
  have equivalent (d : Fin 4) :
      PreimageDigit useZ n z.val i d ↔ PreimageDigit useZ 32 (sample z.val) i d := by
    unfold PreimageDigit digit
    rw [prev_key useZ n z.val d.val hn d.isLt he hq]
  let d := sampleDigit useZ ⟨sample z.val, sample_lt _⟩ i
  obtain ⟨hd, hu⟩ := finite_digits useZ ⟨sample z.val, sample_lt _⟩ i
  have hit := (equivalent d).mpr hd
  change digit useZ i (prev n z.val d.val) = d at hit
  have hp : prev n z.val d.val < n := by
    have := z.isLt
    have := d.isLt
    unfold prev
    split <;> omega
  let c : Fin n := ⟨prev n z.val d.val, hp⟩
  refine ⟨c, ?_, ?_⟩
  · change (prev n z.val d.val + (digit useZ i (prev n z.val d.val)).val) % n = z.val
    rw [hit]
    exact (modular_prev n z.val d.val _ hn z.isLt d.isLt hp).mpr rfl
  · intro c' h
    let e := digit useZ i c'.val
    have hprev := (modular_prev n z.val e.val c'.val hn z.isLt e.isLt c'.isLt).mp h
    have ehit : PreimageDigit useZ n z.val i e := by
      unfold PreimageDigit
      rw [← hprev]
    have same := hu e ((equivalent e).mp ehit)
    apply Fin.ext
    exact hprev.trans (congrArg (fun a : Fin 4 => prev n z.val a.val) same)

/-- In every column an X or Z band permutes the four affected symbols. -/
theorem columnPermutation (useZ : Bool) (c : Nat) :
    ([0, 1, 2, 3] : List (Fin 4)).map (fun i => digit useZ i c) |>.Perm [0, 1, 2, 3] := by
  have sampleKey : key useZ c = key useZ (sample c) := by
    by_cases hc : c < 13
    · simp [sample, hc]
    · have h : ¬ c < 10 := by omega
      have h' : ¬ 16 + c % 4 < 10 := by omega
      cases useZ <;> simp [key, sample, hc, h, h'] <;> omega
  have finite : ∀ (z : Fin 32),
      (([0,1,2,3] : List (Fin 4)).map (fun i => digit useZ i z.val)).Perm [0,1,2,3] := by
    cases useZ <;> decide
  have heq (i : Fin 4) : digit useZ i c = digit useZ i (sample c) := by
    unfold digit
    rw [sampleKey]
  simpa only [heq] using finite ⟨sample c, sample_lt _⟩

end LatinExtension.Bands
