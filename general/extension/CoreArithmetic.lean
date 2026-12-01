import CoreData

/-! Symbolic core calculations in the four-zone Latin-square construction.
    The parameter u = t - 4 is any nonnegative integer. -/
namespace LatinExtension.Core

structure Aff where
  base : Int
  slope : Int
  deriving DecidableEq, BEq, Inhabited, Repr

namespace Aff

def val (v : Aff) (u : Int) : Int := v.base + v.slope*u
def plus (v w : Aff) : Aff := ⟨v.base+w.base, v.slope+w.slope⟩
def minus (v w : Aff) : Aff := ⟨v.base-w.base, v.slope-w.slope⟩
def times (v : Aff) (k : Int) : Aff := ⟨k*v.base, k*v.slope⟩
def shift (v : Aff) (k : Int) : Aff := ⟨v.base+k, v.slope⟩
def nonneg (v : Aff) : Prop := 0 ≤ v.base ∧ 0 ≤ v.slope
def strict (v w : Aff) : Prop := v.base < w.base ∧ v.slope ≤ w.slope
instance (v : Aff) : Decidable v.nonneg := inferInstanceAs (Decidable (_ ∧ _))
instance (v w : Aff) : Decidable (v.strict w) := inferInstanceAs (Decidable (_ ∧ _))

theorem strict_sound {v w : Aff} (h : v.strict w) {u : Int} (hu : 0 ≤ u) :
    v.val u < w.val u :=
  Int.add_lt_add_of_lt_of_le h.1 (Int.mul_le_mul_of_nonneg_right h.2 hu)

theorem nonneg_sound {v : Aff} (h : v.nonneg) {u : Int} (hu : 0 ≤ u) : 0 ≤ v.val u := by
  have hbase := h.1
  have hmul := Int.mul_nonneg h.2 hu
  unfold val
  omega

@[simp] theorem val_minus (v w : Aff) (u : Int) :
    (v.minus w).val u = v.val u - w.val u := by
  simp only [minus, val, Int.sub_mul]
  omega

@[simp] theorem val_times (v : Aff) (k u : Int) :
    (v.times k).val u = k * v.val u := by
  simp only [times, val, Int.mul_add, Int.mul_assoc]

def reduceWith (v order : Aff) (k : Int) : Option Aff :=
  let r := v.minus (order.times k)
  if r.nonneg ∧ r.strict order then some r else none

def reduce (v order : Aff) : Option Aff := reduceWith v order (v.base / order.base)

/-- Reduction checked on coefficients computes the actual modulus for every u >= 0. -/
theorem reduceWith_sound {v order r : Aff} {k u : Int}
    (h : reduceWith v order k = some r) (hu : 0 ≤ u) :
    v.val u % order.val u = r.val u := by
  simp only [reduceWith] at h
  split at h
  next hb =>
    cases h
    let z := v.minus (order.times k)
    have hl : 0 ≤ z.val u := nonneg_sound hb.1 hu
    have hh : z.val u < order.val u := strict_sound hb.2 hu
    have hv : v.val u = z.val u + order.val u * k := by
      simp [z, Int.mul_comm]
    calc
      v.val u % order.val u = (z.val u + order.val u * k) % order.val u :=
        congrArg (fun x => x % order.val u) hv
      _ = z.val u := (Int.add_mul_emod_self_left _ _ _).trans (Int.emod_eq_of_lt hl hh)
  next => contradiction

theorem reduce_sound {v order r : Aff} {u : Int}
    (h : reduce v order = some r) (hu : 0 ≤ u) :
    v.val u % order.val u = r.val u :=
  reduceWith_sound h hu

def residue (v : Aff) (p : Int) : Option Int :=
  if v.slope % p = 0 then some (v.base % p) else none

theorem residue_sound {v : Aff} {p r u : Int} (h : residue v p = some r) :
    v.val u % p = r := by
  unfold residue at h
  split at h
  next hs =>
    cases h
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hs
    simp only [val, hk, Int.mul_assoc, Int.add_mul_emod_self_left]
  next => contradiction

end Aff

private def xHead : Array (Array Int) :=
  #[#[0,3,0,0,1,3,0,0,3,0], #[1,2,2,2,3,1,2,3,1,3],
    #[2,0,1,3,0,0,1,2,0,1], #[3,1,3,1,2,2,3,1,2,2]]
private def xTail : Array (Array Int) := #[#[0,2],#[1,3],#[2,0],#[3,1]]
private def zCycle : Array (Array Int) := #[#[0,0,0,0],#[1,2,2,3],#[2,3,1,2],#[3,1,3,1]]

def squareDelta (band : Kind) (i : Nat) (j : Aff) : Option Int := do
  match band with
  | .p => return if (← j.residue 2) == 0 then (if i == 0 then 2 else -2) else 0
  | .z => return (← (← zCycle[i]?)[(← j.residue 4).toNat]?) - (i : Int)
  | .x =>
    if j.base < 10 then
      guard (j.slope == 0 && decide (0 ≤ j.base))
      return (← (← xHead[i]?)[j.base.toNat]?) - (i : Int)
    else
      guard (decide (0 ≤ j.slope))
      return (← (← xTail[i]?)[(← j.residue 2).toNat]?) - (i : Int)

private theorem residue_at {v : Aff} {p r u : Int} (hr : v.residue p = some r) :
    (Aff.mk (v.val u) 0).residue p = some r := by
  simpa only [Aff.residue, Int.zero_emod, if_true, Option.some.injEq] using
    Aff.residue_sound (u := u) hr

/-- Re-evaluating any successfully selected digit at a specific parameter returns
    the same displacement. This includes the ten-position exceptional prefix. -/
theorem squareDelta_sound {k : Kind} {i : Nat} {j : Aff} {u d : Int}
    (hu : 0 ≤ u) (h : squareDelta k i j = some d) :
    squareDelta k i ⟨j.val u,0⟩ = some d := by
  cases k with
  | p =>
    cases hr : j.residue 2 with
    | none => simp [squareDelta, hr] at h
    | some r =>
      simpa only [squareDelta, hr, residue_at (u := u) hr] using h
  | z =>
    cases hr : j.residue 4 with
    | none => simp [squareDelta, hr] at h
    | some r =>
      simpa only [squareDelta, hr, residue_at (u := u) hr] using h
  | x =>
    by_cases hp : j.base < 10
    · by_cases hs : j.slope = 0
      · have heq : Aff.mk (j.val u) 0 = j := by
          cases j with
          | mk c s => simp_all [Aff.val]
        simpa only [heq] using h
      · simp [squareDelta, hp, hs, guard] at h
        exact Option.noConfusion h
    · by_cases hs : 0 ≤ j.slope
      · have hv : ¬ j.val u < 10 := by
          have := Int.mul_nonneg hs hu
          unfold Aff.val
          omega
        cases hr : j.residue 2 with
        | none => simp [squareDelta, hp, hs, hr] at h
        | some r =>
          simpa [squareDelta, hp, hs, hv, hr, residue_at (u := u) hr] using h
      · simp [squareDelta, hp, hs, guard] at h
        exact Option.noConfusion h

private def four : List Nat := [0,1,2,3]
private def anchor (d : Record) (index : Nat) : Aff :=
  let a : Aff := ⟨d.s0+16, 4⟩
  let m : Aff := ⟨d.s0+d.s1+32, 8⟩
  [⟨0,0⟩, a, m, m.plus a][index]!
private def order (d : Record) := (anchor d 2).times 2
private def size (d : Record) (z : Nat) := if z%2==0 then d.s0 else d.s1
private def rows (d : Record) :=
  four.flatMap fun z => (List.range (size d z)).map fun (i : Nat) => (anchor d z).shift i

private def gapSymbols (d : Record) :=
  [0,1].flatMap fun (z : Nat) =>
    (List.range (2 * size d z)).map fun (i : Nat) => ((anchor d z).times 2).shift i

private def gapCols (d : Record) (w : Witness) : Option (List Aff) :=
  let q := [w.q0,w.q1,-w.q0,-w.q1]
  (four.flatMap fun z =>
    let j := q[(z+3)%4]!
    let count := ((size d z : Int) + q[z]! - j).toNat
    (List.range count).map fun (i : Nat) => (anchor d z).shift (j+i)).mapM
        (fun c => c.reduce (order d))

private structure Trade where
  row : Aff
  kind : Kind
  i : Nat
  shift : Aff

private def affected (d : Record) := d.bands.flatMap fun b =>
  let indices := if b.kind == .p then [0,2] else four
  indices.map fun (i : Nat) => Trade.mk ((anchor d b.zone).shift (b.first+i))
                                  b.kind i ((anchor d b.shiftZone).shift b.offset)

private def symbol (trades : List Trade) (n r c : Aff) : Option Aff := do
  let mut delta := (0 : Int)
  if let some b := trades.find? (fun b => b.row == r) then
    let j ← (c.minus b.shift).reduce n
    delta ← squareDelta b.kind b.i j
  ((r.plus c).shift delta).reduce n

private def checkedWitness (d : Record) (trades : List Trade) (rs syms : List Aff)
    (w : Witness) : Option (List Aff) := do
  guard ([1,-1].contains w.q0 && [1,-1].contains w.q1)
  let cols ← gapCols d w
  guard (decide (w.order.Perm (List.range rs.length)) && cols.length == rs.length)
  let selected ← w.order.mapM fun i => cols[i]?
  let values ← (rs.zip selected).mapM fun rc => symbol trades (order d) rc.1 rc.2
  guard (decide (values.Perm syms))
  return selected

/-- Sample one full prefix and several repetitions of the tail. For X and Z the
    four-column windows at length 32 cover all possible collisions (see PROOF.md). -/
def bandWindows : Bool := [Kind.x, Kind.z].all fun k =>
  let digit (r j : Nat) := (r : Int) +
    (squareDelta k r ⟨(j % 32 : Nat),0⟩).getD (-100)
  (List.range 32).all fun j =>
    decide ((four.map fun r => digit r j).Perm [0,1,2,3]) &&
    [1,2,3].all fun (distance : Nat) => four.all fun r =>
      digit r j != (distance : Int) + digit r (j+distance)

private def bandStats (k : Kind) : Int × Int × Nat :=
  let is := if k == .p then [0,2] else four
  is.foldl (fun acc i =>
    let vals := (List.range 32).map fun (j : Nat) =>
      (squareDelta k i ⟨j,0⟩).getD (-100)
    let lo := vals.foldl min 100
    let hi := vals.foldl max (-100)
    (acc.1 + lo, acc.2.1 + hi, acc.2.2 + (if vals.count hi == 1 then 1 else 0)))
    (0,0,0)

/-- Extrema are combined rowwise because the affected-row sets are disjoint. -/
private def bounded (d : Record) : Bool :=
  let stats := d.bands.foldl (fun acc b =>
    let s := bandStats b.kind
    (acc.1+s.1, acc.2.1+s.2.1, acc.2.2+s.2.2)) ((0,0,0) : Int × Int × Nat)
  let b : Int := d.s0+d.s1
  decide (-b < stats.1 ∧ stats.2.1 = b+1 ∧ 3 ≤ stats.2.2)

def coreOK (d : Record) : Bool := (do
  guard (bounded d)
  guard (d.bands.all fun b => b.zone < 4 && b.shiftZone < 4 &&
    (b.first + (if b.kind == .p then 2 else 3) < size d b.zone) &&
    (b.kind != .z || (d.s0+d.s1)%2 == 0))
  let trades := affected d
  guard ((trades.map Trade.row).eraseDups.length == trades.length)
  let rs := rows d
  let ws ← d.witnesses.mapM (checkedWitness d trades rs (gapSymbols d))
  guard ([(-1 : Int),1].all fun q =>
    (d.witnesses.any fun w => w.q0 == q) && (d.witnesses.any fun w => w.q1 == q))
  guard ((List.range rs.length).all fun i =>
    let choices := ws.map fun cs => cs[i]!
    choices.any fun x => choices.any fun y => decide (x.strict y))
  return () : Option Unit).isSome

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem windows_checked : bandWindows = true := by decide
theorem case17_checked : coreOK case17 = true := by decide
theorem case19_checked : coreOK case19 = true := by decide
theorem case20_checked : coreOK case20 = true := by decide
theorem case21_checked : coreOK case21 = true := by decide
theorem case22_checked : coreOK case22 = true := by decide
theorem case23_checked : coreOK case23 = true := by decide
theorem case24_checked : coreOK case24 = true := by decide
theorem case26_checked : coreOK case26 = true := by decide

#print axioms case17_checked
#print axioms case26_checked
#print axioms Aff.reduce_sound

end LatinExtension.Core
