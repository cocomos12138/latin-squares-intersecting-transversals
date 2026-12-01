import Std

/-! A finite certificate for the three assertions in Ghafari–Wanless, Conjecture 3.
All row and column indices are genuine elements of `Fin n`.  Transversals are
arbitrary functions from rows to columns whose columns and symbols are both
permutations. No list of candidate transversals is assumed exhaustive. -/

namespace LatinCert

abbrev Square (n : Nat) := Fin n → Fin n → Nat
abbrev Choice (n : Nat) := Fin n → Fin n
def indices (n : Nat) : List (Fin n) := List.finRange n
def labels (n : Nat) : List Nat := (indices n).map Fin.val

abbrev IsLatin {n : Nat} (s : Square n) : Prop :=
  (∀ r, ((indices n).map (s r)).Perm (labels n)) ∧
  (∀ c, ((indices n).map (fun r => s r c)).Perm (labels n))

abbrev IsTransversal {n : Nat} (s : Square n) (t : Choice n) : Prop :=
  ((indices n).map (fun r => (t r).val)).Perm (labels n) ∧
  ((indices n).map (fun r => s r (t r))).Perm (labels n)

def PairwiseIntersect {n : Nat} (s : Square n) : Prop :=
  ∀ a b : Choice n, IsTransversal s a → IsTransversal s b → ∃ r, a r = b r

def NoPinned {n : Nat} (s : Square n) : Prop :=
  ∀ r c : Fin n, ∃ t : Choice n, IsTransversal s t ∧ t r ≠ c

/-- Take an integer sum over a list. Using this elementary sum keeps the proof
independent of any algebraic hierarchy or external library. -/
def total {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: as => f a + total as f

private theorem total_perm {α : Type} {a b : List α} (h : a.Perm b) (f : α → Int) :
    total a f = total b f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [total, ih]
  | swap x y l => simp only [total]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem total_map {α β : Type} (as : List α) (f : α → β) (g : β → Int) :
    total (as.map f) g = total as (fun a => g (f a)) := by
  induction as with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

private theorem total_le {α : Type} (l : List α) (a b : α → Int) (h : ∀ r, a r ≤ b r) :
    total l a ≤ total l b := by
  induction l with
  | nil => exact Int.le_refl _
  | cons r rs ih => simp only [total]; exact Int.add_le_add (h r) ih

private theorem total_add {α : Type} (l : List α) (a b : α → Int) :
    total l (fun r => a r + b r) = total l a + total l b := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp only [total, ih]; omega

def raw {n : Nat} (s : Square n) (r c : Fin n) : Int :=
  (s r c : Int) - (r.val : Int) - (c.val : Int)

/-- Select a small representative of the signed cell displacement. Either sign
can be used because the transversal residue for even order is self-negative. -/
def quotient {n : Nat} (sign : Int) (s : Square n) (r c : Fin n) : Int :=
  (sign * raw s r c + (n : Int) / 2) / (n : Int)

def delta {n : Nat} (sign : Int) (s : Square n) (r c : Fin n) : Int :=
  sign * raw s r c - (n : Int) * quotient sign s r c

private theorem total_delta {n : Nat} (sign : Int) (s : Square n) (l : List (Fin n))
    (t : Choice n) :
    total l (fun r => delta sign s r (t r)) =
      sign * (total l (fun r => (s r (t r) : Int)) -
        total l (fun r => (r.val : Int)) - total l (fun r => ((t r).val : Int))) -
      (n : Int) * total l (fun r => quotient sign s r (t r)) := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total]
    rw [ih]
    simp only [delta, raw, Int.mul_add, Int.mul_sub]
    omega

/-- All transversals have a common total displacement modulo n. The exact
multiple comes from summing per-entry quotients in the definition of delta. -/
private theorem transversal_delta {n : Nat} (sign : Int) (s : Square n) (t : Choice n)
    (ht : IsTransversal s t) :
    ∃ k : Int, total (indices n) (fun r => delta sign s r (t r)) =
      sign * (-total (indices n) (fun r => (r.val : Int))) - (n : Int) * k := by
  have hc := total_perm ht.1 (fun z : Nat => (z : Int))
  have hs := total_perm ht.2 (fun z : Nat => (z : Int))
  simp only [labels, total_map] at hc hs
  refine ⟨total (indices n) (fun r => quotient sign s r (t r)), ?_⟩
  rw [total_delta, hc, hs]
  simp

/-- The largest possible sum of the displacements of two distinct cells in a
row is bounded by its largest and second largest displacements. The designated
`top` need not be unique. -/
theorem intersect_of_bounds {n : Nat} (s : Square n) (sign target : Int)
    (lo hi runnerUp : Fin n → Int) (top : Fin n → Fin n)
    (lower : ∀ r c, lo r ≤ delta sign s r c)
    (upper : ∀ r c, delta sign s r c ≤ hi r)
    (offTop : ∀ r c, c ≠ top r → delta sign s r c ≤ runnerUp r)
    (residue : ∀ k : Int,
      total (indices n) lo ≤ sign * (-total (indices n) (fun r => (r.val : Int))) - (n : Int) * k →
      target ≤ sign * (-total (indices n) (fun r => (r.val : Int))) - (n : Int) * k)
    (budget : total (indices n) (fun r => hi r + runnerUp r) < target + target) :
    PairwiseIntersect s := by
  intro a b ha hb
  apply Classical.byContradiction
  intro hn
  have hmin (t : Choice n) (ht : IsTransversal s t) :
      target ≤ total (indices n) (fun r => delta sign s r (t r)) := by
    have h := total_le (indices n) lo (fun r => delta sign s r (t r)) (fun r => lower r (t r))
    obtain ⟨k, hk⟩ := transversal_delta sign s t ht
    rw [hk] at h ⊢
    exact residue k h
  have hrow (r : Fin n) : delta sign s r (a r) + delta sign s r (b r) ≤ hi r + runnerUp r := by
    have hab : a r ≠ b r := fun e => hn ⟨r, e⟩
    by_cases h : a r = top r
    · have h' : b r ≠ top r := fun e => hab (h.trans e.symm)
      exact Int.add_le_add (upper r (a r)) (offTop r (b r) h')
    · have h₁ := offTop r (a r) h
      have h₂ := upper r (b r)
      omega
  have h := total_le (indices n) _ _ hrow
  have hh := Int.add_le_add (hmin a ha) (hmin b hb)
  rw [total_add] at h
  omega

/-- Each cell is missed by at least one independently verified transversal. -/
theorem noPinned_of_witnesses {n k : Nat} (s : Square n) (witness : Fin k → Choice n)
    (valid : ∀ i, IsTransversal s (witness i))
    (cover : ∀ r c : Fin n, (indices k).any (fun i => decide (witness i r ≠ c)) = true) : NoPinned s := by
  intro r c
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp (cover r c)
  exact ⟨witness i, valid i, of_decide_eq_true hi⟩

end LatinCert
