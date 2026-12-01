import LatinCert

/-! The signed-displacement obstruction for an even-order square.  The two
    potentials record cumulative lower bounds for one transversal and upper
    bounds for two row-disjoint transversals. -/
namespace LatinExtension.Intersection

open LatinCert

private theorem total_append {α : Type} (as bs : List α) (f : α → Int) :
    total (as ++ bs) f = total as f + total bs f := by
  induction as with
  | nil => simp [total]
  | cons a as ih => simp [total, ih, Int.add_assoc]

private theorem total_map {α β : Type} (as : List α) (f : α → β) (g : β → Int) :
    total (as.map f) g = total as (fun a => g (f a)) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [total, ih]

private theorem sum_last (n : Nat) (f : Nat → Int) :
    total (indices (n+1)) (fun r => f r.val) =
      total (indices n) (fun r => f r.val) + f n := by
  simp [indices, List.finRange_succ_last, total_append, total_map, total]

private theorem total_labels (n : Nat) :
    2 * total (indices n) (fun r => (r.val : Int)) = (n : Int) * ((n : Int)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_last n (fun i => (i : Int))]
    simp only [Int.mul_add, Int.natCast_succ, Int.add_sub_cancel, Int.add_mul, Int.one_mul]
    rw [ih, Int.mul_sub, Int.mul_one]
    omega

private theorem telescope (n : Nat) (f : Nat → Int) :
    total (indices n) (fun r => f (r.val+1) - f r.val) = f n - f 0 := by
  induction n with
  | zero => simp [indices, total]
  | succ n ih =>
    rw [sum_last n (fun i => f (i+1)-f i), ih]
    omega

private theorem total_perm {α : Type} {as bs : List α} (h : as.Perm bs) (f : α → Int) :
    total as f = total bs f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [total, ih]
  | swap x y xs => simp only [total]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem total_le {α : Type} (as : List α) (f g : α → Int) (h : ∀ a, f a ≤ g a) :
    total as f ≤ total as g := by
  induction as with
  | nil => exact Int.le_refl _
  | cons a as ih => exact Int.add_le_add (h a) ih

private theorem total_add {α : Type} (as : List α) (f g : α → Int) :
    total as (fun a => f a + g a) = total as f + total as g := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [total, ih]; omega

private theorem total_diff {α : Type} (as : List α) (f g j d : α → Int) (n : Int)
    (congruent : ∀ a, n ∣ f a - g a - j a - d a) :
    n ∣ total as f - total as g - total as j - total as d := by
  induction as with
  | nil => simp [total]
  | cons a as ih =>
    obtain ⟨v,hv⟩ := congruent a
    obtain ⟨w,hw⟩ := ih
    refine ⟨v+w, ?_⟩
    simp only [total, Int.mul_add]
    omega

/-- No two transversals can be disjoint when the two cumulative bounds have
    a full-period gap and the displacement agrees with each square entry. -/
theorem of_potentials {n m : Nat} (hn : n = 2*m) (hm : 0 < m)
    (s : Square n) (d : Fin n → Fin n → Int) (lo hi : Nat → Int)
    (entry : ∀ r c, (n : Int) ∣ (s r c : Int) - r.val - c.val - d r c)
    (one : ∀ r c, lo (r.val+1) - lo r.val ≤ d r c)
    (two : ∀ r c e, c ≠ e → d r c + d r e ≤ hi (r.val+1) - hi r.val)
    (lower : -(m : Int) < lo n - lo 0) (upper : hi n - hi 0 < 2*(m : Int)) :
    PairwiseIntersect s := by
  have castn : (n : Int) = 2 * (m : Int) := by omega
  have triangular : total (indices n) (fun r => (r.val : Int)) = (m : Int)*((n : Int)-1) := by
    have ht := total_labels n
    conv at ht => rhs; lhs; rw [castn]
    rw [Int.mul_assoc] at ht
    omega
  have minSum (t : Choice n) (ht : IsTransversal s t) :
      (m : Int) ≤ total (indices n) (fun r => d r (t r)) := by
    have hc := total_perm ht.1 (fun z : Nat => (z : Int))
    have hs := total_perm ht.2 (fun z : Nat => (z : Int))
    simp only [labels, total_map] at hc hs
    have h := total_diff (indices n) _ _ _ _ (n : Int) (fun r => entry r (t r))
    rw [hc, hs, triangular] at h
    have low := total_le (indices n) _ _ (fun r => one r (t r))
    rw [telescope] at low
    obtain ⟨k,hk⟩ := h
    rw [Int.mul_sub, Int.mul_one, Int.mul_comm (m : Int) (n : Int)] at hk
    have eqn : total (indices n) (fun r => d r (t r)) =
        (m : Int) + (n : Int)*(-k-(m : Int)) := by
      simp only [Int.mul_sub, Int.mul_neg]
      omega
    by_cases hp : 0 ≤ -k-(m : Int)
    · have := Int.mul_nonneg (by omega : 0 ≤ (n : Int)) hp
      omega
    · have hneg : -k-(m : Int) ≤ -1 := by omega
      have hb := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ (n : Int))
      simp only [Int.mul_neg, Int.mul_one] at hb
      omega
  intro a b ha hb
  apply Classical.byContradiction
  intro h
  have pair := total_le (indices n) _ _ (fun r => two r (a r) (b r) (fun eq => h ⟨r,eq⟩))
  rw [telescope, total_add] at pair
  have := minSum a ha
  have := minSum b hb
  omega

end LatinExtension.Intersection
