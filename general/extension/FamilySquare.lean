import FamilySquareSlots
import BandLatin
import LatinCert

namespace LatinExtension.Family

def Supported (b : Nat) : Prop :=
  b = 17 ∨ b = 19 ∨ b = 20 ∨ b = 21 ∨ b = 22 ∨ b = 23 ∨ b = 24 ∨ b = 26

def order (b u : Nat) : Nat := 2*b + 16*(u+4)

def size (b z : Nat) : Nat := if z % 2 = 0 then firstSize b else b - firstSize b

def origin (b u : Nat) : Nat → Int
  | 0 => 0
  | 1 => (firstSize b : Int) + 4*(u+4 : Nat)
  | 2 => (b : Int) + 8*(u+4 : Nat)
  | 3 => (b : Int) + 8*(u+4 : Nat) + ((firstSize b : Int) + 4*(u+4 : Nat))
  | _ => order b u

inductive RowRule where
  | fixed
  | swap (base shift : Int) (high : Bool)
  | band (useZ : Bool) (base shift : Int) (i : Fin 4)
  deriving DecidableEq, Repr

def coreRow (b u z j : Nat) : RowRule :=
  match slot b z j with
  | .fixed => .fixed
  | .swap base h off high => .swap (origin b u z + base) (origin b u h + off) high
  | .band useZ base h off i => .band useZ (origin b u z + base) (origin b u h + off) i

def bulkRow (x : Int) (i : Nat) : RowRule :=
  if i = 1 then .swap (x+1) x false
  else if i = 3 then .swap (x+1) x true else .fixed

def zone (b u : Nat) (r : Int) : Nat :=
  if r < origin b u 1 then 0 else if r < origin b u 2 then 1 else if r < origin b u 3 then 2 else 3

def rowRule (b u : Nat) (r : Int) : RowRule :=
  let z := zone b u r
  let j := r - origin b u z
  let p := j - size b z
  if p < 0 then coreRow b u z j.toNat
  else bulkRow (r - p%4) (p%4).toNat

def rowDelta (n : Int) (rule : RowRule) (c : Int) : Int :=
  match rule with
  | .fixed => 0
  | .swap _ shift high => if (c-shift)%2 = 0 then (if high then -2 else 2) else 0
  | .band useZ _ shift i =>
    ((Bands.digit useZ i ((c-shift)%n).toNat).val : Int) - i.val

def displacement (b u : Nat) (r c : Int) := rowDelta (order b u) (rowRule b u r) c

def square (b u : Nat) : LatinCert.Square (order b u) := fun r c =>
  (((r.val : Int) + c.val + displacement b u r.val c.val) % (order b u : Int)).toNat

theorem firstSize_le (b : Nat) : firstSize b ≤ b := by
  unfold firstSize
  split <;> omega

theorem next_origin (b u z : Nat) (hz : z < 4) :
    origin b u (z+1) = origin b u z + size b z + 4*(u+4 : Nat) := by
  have hb := firstSize_le b
  match z with
  | 0 | 1 | 2 | 3 => simp [size,origin,order] <;> omega

theorem zone_at (b u z : Nat) (r : Int) (hz : z < 4)
    (lo : origin b u z ≤ r) (hi : r < origin b u (z+1)) : zone b u r = z := by
  have h1 := next_origin b u 0 (by decide)
  have h2 := next_origin b u 1 (by decide)
  have h3 := next_origin b u 2 (by decide)
  match z with
  | 0 | 1 | 2 | 3 =>
    simp only [Nat.reduceAdd] at *
    unfold zone
    repeat' split
    all_goals omega

theorem rowRule_core (b u z j : Nat) (hz : z < 4) (hj : j < size b z) :
    rowRule b u (origin b u z + j) = coreRow b u z j := by
  have hz' := zone_at b u z (origin b u z + j) hz (by omega) (by rw [next_origin b u z hz]; omega)
  have h : origin b u z + j - origin b u z = (j : Int) := by omega
  simp [rowRule,hz',h,show (j : Int) - size b z < 0 by omega]

theorem rowRule_bulk (b u z k i : Nat) (hz : z < 4) (hk : k < u+4) (hi : i < 4) :
    rowRule b u (origin b u z + size b z + 4*(k:Int) + i) =
    bulkRow (origin b u z + size b z + 4*(k:Int)) i := by
  let x := origin b u z + size b z + 4*(k:Int)
  have hz' := zone_at b u z (x+i) hz (by dsimp [x]; omega)
    (by rw [next_origin b u z hz]; dsimp [x]; omega)
  change rowRule b u (x+i) = bulkRow x i
  have hp : x+i-origin b u z-size b z = 4*(k:Int)+i := by dsimp [x]; omega
  have hm : (4*(k:Int)+i)%4 = i := by omega
  simp [rowRule,hz',hp,hm,show ¬4*(k:Int)+i<0 by omega]

theorem row_cases (b u : Nat) (r : Int) (lo : 0 ≤ r) (hi : r < order b u) :
    (∃ z j : Nat, z<4 ∧ j<size b z ∧ r=origin b u z+j) ∨
    (∃ z k i : Nat, z<4 ∧ k<u+4 ∧ i<4 ∧ r=origin b u z+size b z+4*(k:Int)+i) := by
  let z := zone b u r
  have h : z < 4 ∧ origin b u z ≤ r ∧ r < origin b u (z+1) := by
    dsimp [z,zone]
    repeat' split
    all_goals simp_all [origin] <;> omega
  rw [next_origin b u z h.1] at h
  by_cases hc : r < origin b u z + size b z
  · exact Or.inl ⟨z,(r-origin b u z).toNat,h.1,by omega,by omega⟩
  · let p := r-origin b u z-size b z
    exact Or.inr ⟨z,(p/4).toNat,(p%4).toNat,h.1,by dsimp [p]; omega,by omega,by dsimp [p]; omega⟩

end LatinExtension.Family
