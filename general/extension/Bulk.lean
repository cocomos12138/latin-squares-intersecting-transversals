import Std

/-! The repeated eight-row block from the four-zone construction.
    Coordinates before the final reduction are signed integers. -/
namespace LatinExtension

private def rows : List (Fin 4) := List.finRange 4

def localColumn (i : Fin 4) (positive : Bool) : Int :=
  (#[1, 3, 0, 2] : Array Int)[i.val]! + if positive then 1 else -1

def tradeDisplacement (i : Fin 4) (columnOffset : Int) : Int :=
  if columnOffset % 2 = 0 then
    if i.val = 1 then 2 else if i.val = 3 then -2 else 0
  else 0

def localSymbol (i : Fin 4) (positive : Bool) : Int :=
  (i.val : Int) + localColumn i positive + tradeDisplacement i (localColumn i positive)

/-- Each four-row selection takes its four assigned columns exactly once. -/
theorem blockColumns (positive : Bool) :
    (rows.map (fun i => localColumn i positive)).Perm
      (if positive then [1, 2, 3, 4] else [-1, 0, 1, 2]) := by
  cases positive <;> decide

private theorem pairedOffsets (positive : Bool) :
    ((rows.map (fun i => localSymbol i positive)) ++
     (rows.map (fun i => localSymbol i (!positive)))).Perm
      [0, 1, 2, 3, 4, 5, 6, 7] := by
  cases positive <;> decide

/-- Opposite blocks at x and x+m cover the eight successive symbols
    starting at 2*x modulo the order 2*m. -/
theorem pairedBlocks (x m : Int) (positive : Bool) :
    ((rows.map (fun i => (2*x + localSymbol i positive) % (2*m))) ++
     (rows.map (fun i => (2*(x+m) + localSymbol i (!positive)) % (2*m)))).Perm
      (([0, 1, 2, 3, 4, 5, 6, 7] : List Int).map
        (fun j => (2*x + j) % (2*m))) := by
  have shift (k : Int) : (2*(x+m)+k) % (2*m) = (2*x+k) % (2*m) := by
    have h : 2*(x+m)+k = (2*x+k) + (2*m)*1 := by omega
    rw [h, Int.add_mul_emod_self_left]
  simp only [shift]
  simpa only [List.map_append, List.map_map, Function.comp_def] using
    (pairedOffsets positive).map (fun j => (2*x+j) % (2*m))

/-- Opposite signs in an ordinary row always choose different columns at any order > 2. -/
theorem oppositeSignsMiss (x n : Int) (hn : n > 2) (i : Fin 4) :
    (x + localColumn i true) % n ≠ (x + localColumn i false) % n := by
  intro h
  have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  have hd : (x + localColumn i true) - (x + localColumn i false) = 2 := by
    unfold localColumn
    simp
    omega
  rw [hd, Int.emod_eq_of_lt (by decide) hn] at hz
  contradiction

end LatinExtension
