import FinitePerm

/-! A finite Latin square is checked with right inverses for each row and column.
The entries, right inverses, witnesses and row bounds are stored as sequences
of unsigned bytes, low byte first. Decoding is ordinary natural-number arithmetic. -/
namespace LatinExtension.Small
open LatinCert

def byte (a i : Nat) := (a >>> (8*i)) % 256

structure Data where
  n : Nat
  nw : Nat
  table : Nat
  rowInv : Nat
  colInv : Nat
  choices : Nat
  witnessColInv : Nat
  witnessSymInv : Nat
  alternate : Nat
  lower : Nat
  upper : Nat
  second : Nat
  topCol : Nat

def Data.cell (d : Data) (r c : Nat) := byte d.table (r*d.n+c)
def Data.square (d : Data) : Square d.n := fun r c => d.cell r.val c.val
def Data.col (d : Data) (w r : Nat) := byte d.choices (w*d.n+r) % d.n
def Data.witness (d : Data) (hn : 0 < d.n) (w : Nat) : Choice d.n :=
  fun r => ⟨d.col w r.val, Nat.mod_lt _ hn⟩
def Data.disp (d : Data) (r c : Nat) : Int :=
  let v := (d.cell r c : Int) - r - c
  v - (d.n : Int) * ((v + (d.n : Int)/2) / d.n)
def bound (a r : Nat) := (byte a r : Int) - 128

def every (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

theorem every_at {n : Nat} {p : Nat → Bool} (h : every n p = true)
    (i : Nat) (hi : i < n) : p i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

def Data.latinCheck (d : Data) : Bool := every d.n fun i => every d.n fun j =>
  let c := byte d.rowInv (i*d.n+j)
  let r := byte d.colInv (i*d.n+j)
  decide (c < d.n ∧ d.cell i c = j ∧ r < d.n ∧ d.cell r i = j)

theorem latin {d : Data} (ok : d.latinCheck = true) : IsLatin d.square := by
  have check (i j : Fin d.n) := of_decide_eq_true (every_at (every_at ok i i.isLt) j j.isLt)
  constructor
  · intro i
    apply perm_of_surjective
    intro j
    exact ⟨⟨_, (check i j).1⟩, (check i j).2.1⟩
  · intro i
    apply perm_of_surjective
    intro j
    exact ⟨⟨_, (check i j).2.2.1⟩, (check i j).2.2.2⟩

def Data.witnessCheck (d : Data) : Bool := every d.nw fun w => every d.n fun j =>
  let r := byte d.witnessColInv (w*d.n+j)
  let s := byte d.witnessSymInv (w*d.n+j)
  decide (r < d.n ∧ d.col w r = j ∧ s < d.n ∧ d.cell s (d.col w s) = j)

def Data.missCheck (d : Data) : Bool := every d.n fun r =>
  let w := byte d.alternate r
  decide (w < d.nw ∧ d.col w r ≠ d.col 0 r)

theorem noPinned {d : Data} (hn : 0 < d.n) (hw : 0 < d.nw)
    (wk : d.witnessCheck = true) (mk : d.missCheck = true) : NoPinned d.square := by
  have valid (w : Nat) (h : w < d.nw) : IsTransversal d.square (d.witness hn w) := by
    have check (j : Fin d.n) := of_decide_eq_true (every_at (every_at wk w h) j j.isLt)
    constructor
    · apply perm_of_surjective
      intro j
      exact ⟨⟨_, (check j).1⟩, (check j).2.1⟩
    · apply perm_of_surjective
      intro j
      exact ⟨⟨_, (check j).2.2.1⟩, (check j).2.2.2⟩
  intro r c
  by_cases he : d.witness hn 0 r = c
  · obtain ⟨h₁, h₂⟩ := of_decide_eq_true (every_at mk r r.isLt)
    exact ⟨_, valid _ h₁, fun h => h₂ (congrArg Fin.val (h.trans he.symm))⟩
  · exact ⟨_, valid 0 hw, he⟩

def Data.boundsCheck (d : Data) : Bool := every d.n fun r => every d.n fun c =>
  let z := d.disp r c
  decide (bound d.lower r ≤ z ∧ z ≤ bound d.upper r ∧
    (c ≠ byte d.topCol r % d.n → z ≤ bound d.second r))

theorem intersect {d : Data} (hn : 0 < d.n) (target : Int) (ok : d.boundsCheck = true)
    (residue : ∀ k : Int, total (indices d.n) (fun r => bound d.lower r.val) ≤
      -total (indices d.n) (fun r => (r.val : Int)) - (d.n : Int)*k →
      target ≤ -total (indices d.n) (fun r => (r.val : Int)) - (d.n : Int)*k)
    (budget : total (indices d.n) (fun r => bound d.upper r.val + bound d.second r.val)
      < target+target) : PairwiseIntersect d.square := by
  have eq (r c : Fin d.n) : delta 1 d.square r c = d.disp r.val c.val := by
    simp [delta, quotient, raw, Data.square, Data.disp]
  have check (r c : Fin d.n) := of_decide_eq_true (every_at (every_at ok r r.isLt) c c.isLt)
  apply intersect_of_bounds d.square 1 target (fun r => bound d.lower r.val)
    (fun r => bound d.upper r.val) (fun r => bound d.second r.val)
    (fun r => ⟨byte d.topCol r.val % d.n, Nat.mod_lt _ hn⟩)
  · intro r c; rw [eq]; exact (check r c).1
  · intro r c; rw [eq]; exact (check r c).2.1
  · intro r c h; rw [eq]; exact (check r c).2.2 (fun e => h (Fin.ext e))
  · simpa using residue
  · exact budget

end LatinExtension.Small
