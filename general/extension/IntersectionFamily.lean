import FamilySquare
import Intersection
import IntersectionDigits

namespace LatinExtension.Family

open LatinCert Intersection

/-! In lower mode a row contributes its minimum. In pair mode it contributes
    a bound on the displacement of two distinct selected columns. -/
private def weight (pair : Bool) : RowRule → Int
  | .fixed => 0
  | .swap _ _ high => if pair then (if high then 0 else 4) else (if high then -2 else 0)
  | .band z _ _ i => if pair then digitPair z i else digitLower z i

private theorem weight_lower (rule : RowRule) (n c : Int) :
    weight false rule ≤ rowDelta n rule c := by
  cases rule with
  | fixed => exact Int.le_refl _
  | swap _ shift high =>
    cases high <;> simp only [weight,rowDelta, Bool.false_eq_true, ↓reduceIte] <;> split <;> decide
  | band z _ shift i => exact digit_lower_bound _ _ _

private theorem weight_pair (rule : RowRule) (n c e : Int) (hc : 0 ≤ c) (hc' : c < n)
    (he : 0 ≤ e) (he' : e < n) (hne : c ≠ e) :
    rowDelta n rule c + rowDelta n rule e ≤ weight true rule := by
  cases rule with
  | fixed => change (0 : Int) + 0 ≤ 0; decide
  | swap _ shift high =>
    by_cases hc : (c-shift)%2=0 <;> by_cases he : (e-shift)%2=0 <;>
      cases high <;> simp [weight,rowDelta,hc,he]
  | band z _ shift i =>
    exact digit_pair_bound _ _ _ _ (shifted_column_ne shift hc hc' he he' hne)

/-- Sum over consecutive integer positions, using an explicit start and length. -/
private def mass (f : Int → Int) (x : Int) : Nat → Int
  | 0 => 0
  | k+1 => mass f x k + f (x+k)

private theorem mass_add (f : Int → Int) (x : Int) (k m : Nat) :
    mass f x (k+m) = mass f x k + mass f (x+k) m := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    rw [Nat.add_succ, mass, ih, mass]
    simp only [Int.natCast_add, Int.add_assoc]

private theorem mass_congr (f g : Int → Int) (x y : Int) (k : Nat)
    (h : ∀ j : Nat, j < k → f (x+j) = g (y+j)) :
    mass f x k = mass g y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mass, mass, ih (fun j hj => h j (by omega)), h k (by omega)]

private def coreMass (pair : Bool) (b z : Nat) : Int :=
  mass (fun j => weight pair (coreRow b 0 z j.toNat)) 0 (size b z)

private def coreTotal (pair : Bool) (b : Nat) : Int :=
  coreMass pair b 0 + coreMass pair b 1 + coreMass pair b 2 + coreMass pair b 3

private theorem core_independent (pair : Bool) (b u z j : Nat) :
    weight pair (coreRow b u z j) = weight pair (coreRow b 0 z j) := by
  unfold coreRow
  cases slot b z j <;> rfl

private def blockMass (pair : Bool) : Int := if pair then 4 else -2

private theorem block_budget (pair : Bool) (b u z k : Nat) (hz : z < 4) (hk : k < u+4) :
    mass (fun r => weight pair (rowRule b u r)) (origin b u z + size b z + 4*(k:Int)) 4 =
      blockMass pair := by
  let x := origin b u z + size b z + 4*(k:Int)
  change mass _ x 4 = _
  rw [mass_congr _ (fun i => weight pair (bulkRow x i.toNat)) x 0 4 ?_]
  · cases pair <;> rfl
  · intro j hj
    rw [rowRule_bulk b u z k j hz hk hj]
    simp [x]

private theorem bulk_budget (pair : Bool) (b u z k : Nat) (hz : z < 4) (hk : k ≤ u+4) :
    mass (fun r => weight pair (rowRule b u r)) (origin b u z + size b z) (4*k) =
      (k : Int) * blockMass pair := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [Nat.mul_succ, mass_add, ih (by omega)]
    have cast : ((4*k : Nat) : Int) = 4*(k : Int) := by omega
    rw [cast, block_budget pair b u z k hz (by omega), Int.natCast_succ, Int.add_mul, Int.one_mul]

private theorem zone_budget (pair : Bool) (b u z : Nat) (hz : z < 4) :
    mass (fun r => weight pair (rowRule b u r)) (origin b u z) (size b z+4*(u+4)) =
      coreMass pair b z + ((u+4 : Nat) : Int) * blockMass pair := by
  rw [mass_add, bulk_budget _ _ _ _ _ hz (by omega)]
  unfold coreMass
  congr 1
  apply mass_congr
  intro j hj
  rw [rowRule_core b u z j hz hj]
  simp [core_independent]

private theorem origin_nonneg (b u z : Nat) : 0 ≤ origin b u z := by
  unfold origin
  split <;> omega

private def potential (pair : Bool) (b u : Nat) : Nat → Int :=
  mass (fun r => weight pair (rowRule b u r)) 0

private theorem next_potential (pair : Bool) (b u z : Nat) (hz : z < 4) :
    potential pair b u (origin b u (z+1)).toNat =
      potential pair b u (origin b u z).toNat +
        (coreMass pair b z + ((u+4 : Nat) : Int) * blockMass pair) := by
  have h := next_origin b u z hz
  have hn := origin_nonneg b u z
  have he : (origin b u (z+1)).toNat = (origin b u z).toNat + (size b z + 4*(u+4)) := by omega
  unfold potential
  rw [he, mass_add, Int.zero_add, Int.toNat_of_nonneg hn, zone_budget pair b u z hz]

private theorem total_potential (pair : Bool) (b u : Nat) :
    potential pair b u (order b u) = coreTotal pair b + 4*(((u+4 : Nat) : Int)*blockMass pair) := by
  have h0 := next_potential pair b u 0 (by decide)
  have h1 := next_potential pair b u 1 (by decide)
  have h2 := next_potential pair b u 2 (by decide)
  have h3 := next_potential pair b u 3 (by decide)
  simp only [Nat.reduceAdd] at h0 h1 h2 h3
  have zero : potential pair b u (origin b u 0).toNat = 0 := rfl
  have last : (origin b u 4).toNat = order b u := by simp [origin]
  rw [last] at h3
  unfold coreTotal
  omega

set_option maxRecDepth 10000 in
private theorem finite_budgets (b : Nat) (h : Supported b) :
    -(b : Int) < coreTotal false b ∧ coreTotal true b < 2*(b : Int) := by
  rcases h with h|h|h|h|h|h|h|h <;> subst b <;> decide

/-- The full family, evaluated at an arbitrary parameter, has pairwise
    intersecting transversals. Each step of the finite and bulk row budgets
    contributes to the same telescoping sums. -/
theorem pairwise (b u : Nat) (hb : Supported b) : PairwiseIntersect (square b u) := by
  let n := order b u
  let m := b+8*(u+4)
  have hn : n = 2*m := by dsimp [n,m,order]; omega
  have hm : 0 < m := by dsimp [m]; omega
  let d := fun (r c : Fin n) => displacement b u r.val c.val
  apply of_potentials hn hm (square b u) d (potential false b u) (potential true b u)
  · intro r c
    let v := (r.val : Int)+c.val+d r c
    change (n : Int) ∣ ↑(v%n).toNat - r.val - c.val - d r c
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    refine ⟨-(v/(n : Int)), ?_⟩
    have he := Int.emod_add_ediv v (n : Int)
    rw [Int.mul_neg]
    dsimp [v] at he ⊢
    omega
  · intro r c
    have h := weight_lower (rowRule b u r.val) (order b u) c.val
    simp only [potential,mass,Int.zero_add,d,displacement]
    omega
  · intro r c e hne
    have h := weight_pair (rowRule b u r.val) (order b u) c.val e.val (by omega)
      (by have := c.isLt; omega) (by omega) (by have := e.isLt; omega)
      (fun h => hne (Fin.ext (by omega)))
    simp only [potential,mass,Int.zero_add,d,displacement]
    omega
  · have h := (finite_budgets b hb).1
    have he := total_potential false b u
    dsimp [blockMass] at he
    change -(m : Int) < potential false b u (order b u) - 0
    dsimp [m]
    omega
  · have h := (finite_budgets b hb).2
    have he := total_potential true b u
    dsimp [blockMass] at he
    change potential true b u (order b u) - 0 < 2*(m : Int)
    dsimp [m]
    omega

end LatinExtension.Family
