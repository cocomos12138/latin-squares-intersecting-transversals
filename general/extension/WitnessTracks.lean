import FinitePerm

/-! A parametric witness is a finite list of arithmetic progressions of selected
    cells. The progression index k and the order parameter u both start at zero.
    Lengths are either one or u+2 (the interior ordinary blocks of a zone).
    Only the natural affine coefficients of the three projections are data. -/
namespace LatinExtension.Tracks
open LatinCert

structure Line where
  base : Nat
  slope : Nat
  step : Nat
  deriving DecidableEq, Repr, Inhabited

def Line.val (p : Line) (u k : Nat) : Nat := p.base + p.slope*u + p.step*k

structure Track where
  many : Bool
  row : Line
  col : Line
  sym : Line
  deriving DecidableEq, Repr, Inhabited

def count (many : Bool) (u : Nat) := if many then u+2 else 1

/-- Maximum coordinate over one track, as an affine function of the order parameter. -/
def high (p : Line) (m : Bool) : Line :=
  if m then ⟨p.base+p.step,p.slope+p.step,0⟩ else ⟨p.base,p.slope,0⟩

private theorem le_high (p : Line) (m : Bool) (u k : Nat) (hk : k < count m u) :
    p.val u k ≤ (high p m).val u 0 := by
  cases m with
  | false => simp [count] at hk; simp [hk, high, Line.val]
  | true =>
    have hk' : k ≤ u+1 := by simp [count] at hk; omega
    have hm := Nat.mul_le_mul_left p.step hk'
    simp [high, Line.val, Nat.add_mul, Nat.mul_add] at *
    omega

def ltEvery (p q : Line) : Bool := p.base < q.base && p.slope ≤ q.slope

private theorem ltEvery_sound {p q : Line} (h : ltEvery p q) (u : Nat) :
    p.val u 0 < q.val u 0 := by
  simp [ltEvery] at h
  have := Nat.mul_le_mul_right u h.2
  simp [Line.val]
  omega

def diffResidue (p q : Line) (g : Nat) : Bool :=
  p.base % g != q.base % g && p.slope % g == 0 && q.slope % g == 0 &&
  p.step % g == 0 && q.step % g == 0

private theorem residue_val (p : Line) {g : Nat} (a : p.slope % g = 0)
    (b : p.step % g = 0) (u k : Nat) : p.val u k % g = p.base % g := by
  obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero a
  obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero b
  simp [Line.val, hv, hw, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Two progressions are disjoint if their ranges are disjoint or if every
    entry of one has a different residue from every entry of the other. -/
def separated (x : Track) (p : Line) (y : Track) (q : Line) : Bool :=
  ltEvery (high p x.many) q || ltEvery (high q y.many) p ||
  [2,4,8].any (diffResidue p q)

private theorem separated_sound {x y : Track} {p q : Line}
    (h : separated x p y q) (u k l : Nat) (hk : k < count x.many u)
    (hl : l < count y.many u) : p.val u k ≠ q.val u l := by
  simp only [separated, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ((h|h)|⟨g,_,hg⟩)
  · have hi := le_high p _ u k hk
    have hlt := ltEvery_sound h u
    have lo : q.val u 0 ≤ q.val u l := by simp [Line.val]
    omega
  · have hi := le_high q _ u l hl
    have hlt := ltEvery_sound h u
    have lo : p.val u 0 ≤ p.val u k := by simp [Line.val]
    omega
  · simp [diffResidue] at hg
    intro eq
    have hh := congrArg (· % g) eq
    dsimp only at hh
    rw [residue_val p hg.1.1.1.2 hg.1.2, residue_val q hg.1.1.2 hg.2] at hh
    exact hg.1.1.1.1 hh

def points (ts : List Track) (u : Nat) : List (Track × Nat) :=
  ts.flatMap fun x => (List.range (count x.many u)).map (fun k => (x,k))

theorem mem_points {ts : List Track} {u k : Nat} {x : Track} :
    (x,k) ∈ points ts u ↔ x ∈ ts ∧ k < count x.many u := by
  simp [points]

def projected (ts : List Track) (p : Track → Line) (u : Nat) : List Nat :=
  (points ts u).map (fun (x,k) => (p x).val u k)

private theorem mem_projected {ts : List Track} {p : Track → Line} {u v : Nat} :
    v ∈ projected ts p u ↔ ∃ x ∈ ts, ∃ k < count x.many u, (p x).val u k = v := by
  constructor
  · intro h
    obtain ⟨⟨x,k⟩,hp,hv⟩ := List.mem_map.mp h
    exact ⟨x,(mem_points.mp hp).1,k,(mem_points.mp hp).2,hv⟩
  · rintro ⟨x,hx,k,hk,rfl⟩
    exact List.mem_map.mpr ⟨(x,k),mem_points.mpr ⟨hx,hk⟩,rfl⟩

/-- Each projected track is injective and distinct tracks have disjoint projections. -/
def ordered (ts : List Track) (p : Track → Line) : Bool :=
  ts.all (fun x => !x.many || 0 < (p x).step) &&
  decide (ts.Pairwise fun x y => separated x (p x) y (p y) = true)

private theorem projected_nodup {ts : List Track} {p : Track → Line}
    (h : ordered ts p) (u : Nat) : (projected ts p u).Nodup := by
  unfold ordered at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm,hs⟩ := h
  induction ts with
  | nil => simp [projected, points]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    have rest := ih (fun t ht => hm t (List.mem_cons_of_mem _ ht)) hs.2
    have decomp : projected (x::xs) p u =
        ((List.range (count x.many u)).map fun k => (p x).val u k) ++ projected xs p u := by
      simp [projected, points, Function.comp_def]
    rw [decomp, List.Nodup, List.pairwise_append]
    refine ⟨?_,rest,?_⟩
    · have hx := hm x (List.mem_cons_self ..)
      by_cases z : x.many = true
      · have pos : 0 < (p x).step := by simpa [z] using hx
        apply List.pairwise_iff_getElem.mpr
        intro a b ha hb hab eq
        simp [List.getElem_range, Line.val] at eq
        have ineq := Nat.mul_lt_mul_of_pos_left hab pos
        omega
      · simp [count, z, show List.range 1 = [0] by decide]
    · intro a ha b hb
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,l,hl,rfl⟩ := mem_projected.mp hb
      exact separated_sound (hs.1 _ hy) u k l (List.mem_range.mp hk) hl

def lengths (ts : List Track) : Nat × Nat :=
  ((ts.map fun x => if x.many then 2 else 1).sum,
   (ts.map fun x => if x.many then 1 else 0).sum)

private theorem points_length (ts : List Track) (u : Nat) :
    (points ts u).length = (lengths ts).1 + (lengths ts).2*u := by
  induction ts with
  | nil => simp [points, lengths]
  | cons x xs ih =>
    have hh : (points (x::xs) u).length = count x.many u + (points xs u).length := by
      simp [points]
    rw [hh,ih]
    cases h : x.many <;> simp [lengths, count, h, Nat.add_mul] <;> omega

structure Cert (n : Line) (ts : List Track) : Prop where
  lengthOK : lengths ts = (n.base,n.slope)
  rows : ordered ts Track.row
  cols : ordered ts Track.col
  syms : ordered ts Track.sym
  bounds : ∀ x ∈ ts, (ltEvery (high x.row x.many) n &&
    ltEvery (high x.col x.many) n && ltEvery (high x.sym x.many) n) = true

instance (n : Line) (ts : List Track) : Decidable (Cert n ts) :=
  decidable_of_iff
    (lengths ts = (n.base,n.slope) ∧ ordered ts Track.row = true ∧
     ordered ts Track.col = true ∧ ordered ts Track.sym = true ∧
     (∀ x ∈ ts, (ltEvery (high x.row x.many) n &&
      ltEvery (high x.col x.many) n && ltEvery (high x.sym x.many) n) = true))
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩, fun z => ⟨z.1,z.2,z.3,z.4,z.5⟩⟩

theorem proj_perm {n : Line} {ts : List Track} (z : Cert n ts) (u : Nat) (p : Track → Line)
    (ord : ordered ts p) (lt : ∀ x ∈ ts, ltEvery (high (p x) x.many) n) :
    (projected ts p u).Perm (labels (n.val u 0)) := by
  rw [labels_range]
  apply perm_of_subset_length (projected_nodup ord u)
  · intro a ha
    obtain ⟨x,hx,k,hk,rfl⟩ := mem_projected.mp ha
    exact List.mem_range.mpr (Nat.lt_of_le_of_lt (le_high _ _ _ _ hk) (ltEvery_sound (lt x hx) u))
  · simp [projected,points_length,z.lengthOK,Line.val]


private theorem map_inj {α : Type} {f : α → Nat} {xs : List α}
    (nd : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : f a = f b) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with hax|haTail
    · rcases List.mem_cons.mp hb with hbx|hbTail
      · exact hax.trans hbx.symm
      · exact False.elim (hn (List.mem_map.mpr ⟨_,hbTail,eq.symm.trans (congrArg f hax)⟩))
    · rcases List.mem_cons.mp hb with hbx|hbTail
      · exact False.elim (hn (List.mem_map.mpr ⟨_,haTail,eq.trans (congrArg f hbx)⟩))
      · exact ih ht haTail hbTail

def Coordinates {n : Nat} (s : Square n) (u : Nat) (ts : List Track) :=
  ∀ x ∈ ts, ∀ k < count x.many u, ∀ r c : Fin n,
    r.val = x.row.val u k → c.val = x.col.val u k → s r c = x.sym.val u k

structure Selection {n : Nat} (s : Square n) (u : Nat) (ts : List Track) where
  choice : Choice n
  transversal : IsTransversal s choice
  atPoint : ∀ x ∈ ts, ∀ k < count x.many u, ∀ r : Fin n,
       r.val = x.row.val u k → (choice r).val = x.col.val u k

/-- Invert the row projection to obtain a transversal. The column and symbol
    permutations then transfer to that same choice of cells. -/
theorem has_selection {n : Line} {ts : List Track} (z : Cert n ts)
    (u : Nat) (s : Square (n.val u 0)) (cells : Coordinates s u ts) :
    Nonempty (Selection s u ts) := by
  have bounds (x : Track) (hx : x ∈ ts) := z.bounds x hx
  simp only [Bool.and_eq_true] at bounds
  have rowPerm := proj_perm z u Track.row z.rows (fun x hx => (bounds x hx).1.1)
  have colPerm := proj_perm z u Track.col z.cols (fun x hx => (bounds x hx).1.2)
  have symPerm := proj_perm z u Track.sym z.syms (fun x hx => (bounds x hx).2)
  have inLabels (r : Fin (n.val u 0)) : r.val ∈ labels (n.val u 0) := by
    rw [labels_range]; exact List.mem_range.mpr r.isLt
  let P := Track × Nat
  let rv : P → Nat := fun (x,k) => x.row.val u k
  let cv : P → Nat := fun (x,k) => x.col.val u k
  have lookup (r : Fin (n.val u 0)) : ∃ p ∈ points ts u, rv p = r.val := by
    exact List.mem_map.mp (rowPerm.mem_iff.mpr (inLabels r))
  let find (r : Fin (n.val u 0)) := Classical.choose (lookup r)
  have spec (r : Fin (n.val u 0)) := Classical.choose_spec (lookup r)
  have cBound (p : P) (hp : p ∈ points ts u) : cv p < n.val u 0 := by
    have h := colPerm.mem_iff.mp (List.mem_map.mpr ⟨p,hp,rfl⟩)
    rw [labels_range] at h
    exact List.mem_range.mp h
  let t (r : Fin (n.val u 0)) : Fin (n.val u 0) := ⟨cv (find r),cBound _ (spec r).1⟩
  have atPoint (x : Track) (hx : x ∈ ts) (k : Nat) (hk : k < count x.many u)
        (r : Fin (n.val u 0)) (hr : r.val = x.row.val u k) : (t r).val = x.col.val u k := by
    have h := @map_inj P rv (points ts u) (projected_nodup z.rows u) (find r) (x,k)
      (spec r).1 (mem_points.mpr ⟨hx,hk⟩) ((spec r).2.trans hr)
    exact congrArg cv h
  have rBound (x : Track) (hx : x ∈ ts) (k : Nat) (hk : k < count x.many u) :
      x.row.val u k < n.val u 0 := by
    exact Nat.lt_of_le_of_lt (le_high _ _ _ _ hk) (ltEvery_sound (bounds x hx).1.1 u)
  refine ⟨⟨t,⟨perm_of_surjective _ ?_,perm_of_surjective _ ?_⟩,atPoint⟩⟩
  · intro c
    obtain ⟨x,hx,k,hk,eq⟩ := mem_projected.mp (colPerm.mem_iff.mpr (inLabels c))
    exact ⟨⟨_,rBound x hx k hk⟩,(atPoint x hx k hk _ rfl).trans eq⟩
  · intro s'
    obtain ⟨x,hx,k,hk,eq⟩ := mem_projected.mp (symPerm.mem_iff.mpr (inLabels s'))
    let r : Fin (n.val u 0) := ⟨_,rBound x hx k hk⟩
    exact ⟨r,(cells x hx k hk r (t r) rfl (atPoint x hx k hk r rfl)).trans eq⟩

def misses (x y : Track) : Bool :=
  x.many == y.many && x.row == y.row && x.col.step == y.col.step &&
    (ltEvery x.col y.col || ltEvery y.col x.col)

def covered (g₀ : List Track) (gs : List (List Track)) : Bool :=
  g₀.all (fun x => gs.any (fun g => g.any (misses x)))

theorem noPinned_of_covered {n : Line} {N : Nat} (u : Nat) (size_eq : n.val u 0 = N) (s : Square N)
    (g₀ : List Track) (gs : List (List Track))
    (h0 : g₀ ∈ gs) (hcert : ∀ g ∈ gs, Cert n g) (hcell : ∀ g ∈ gs, Coordinates s u g)
    (cover : covered g₀ gs) : NoPinned s := by
  subst N
  intro r c
  let sel (g : List Track) (h : g ∈ gs) := Classical.choice (has_selection (hcert g h) u s (hcell g h))
  have cert := hcert g₀ h0
  have bound (x : Track) (hx : x ∈ g₀) := cert.bounds x hx
  simp only [Bool.and_eq_true] at bound
  have perm := proj_perm cert u Track.row cert.rows (fun x hx => (bound x hx).1.1)
  have hr : r.val ∈ labels (n.val u 0) := by rw [labels_range]; exact List.mem_range.mpr r.isLt
  obtain ⟨x,hx,k,hk,heq⟩ := mem_projected.mp (perm.mem_iff.mpr hr)
  have at₀ := (sel g₀ h0).atPoint x hx k hk r heq.symm
  by_cases z : (sel g₀ h0).choice r = c
  · have h := List.all_eq_true.mp cover x hx
    obtain ⟨g,hg,hy⟩ := List.any_eq_true.mp h
    obtain ⟨y,hy,miss⟩ := List.any_eq_true.mp hy
    simp only [misses,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at miss
    have at₁ := (sel g hg).atPoint y hy k (miss.1.1.1 ▸ hk) r (miss.1.1.2 ▸ heq.symm)
    refine ⟨(sel g hg).choice,(sel g hg).transversal,?_⟩
    intro eq
    have same := congrArg Fin.val (z.trans eq.symm)
    rw [at₀,at₁] at same
    obtain ⟨⟨⟨_,_⟩,step⟩,lt|lt⟩ := miss
    all_goals
      have hlt := ltEvery_sound lt u
      simp [Line.val,step] at hlt same
      omega
  · exact ⟨(sel g₀ h0).choice,(sel g₀ h0).transversal,z⟩

end LatinExtension.Tracks
