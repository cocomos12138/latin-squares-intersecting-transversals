import WitnessTracks
import FamilySquare
import IntersectionDigits

/-! Endpoint certificates for the actual symbol in each affine witness segment. -/
namespace LatinExtension.Tracks
open Family

inductive Place where
  | core (z j : Nat)
  | bulk (z i : Nat) (block : Line)
  deriving DecidableEq, Inhabited, Repr

structure Piece where
  site : Place
  track : Track
  deriving DecidableEq, Inhabited, Repr

structure Expr where
  base : Int
  slope : Int
  step : Int
  deriving DecidableEq, Inhabited

namespace Expr

def val (e : Expr) (u k : Nat) : Int := e.base + e.slope*u + e.step*k
def lit (c : Int) : Expr := ⟨c,0,0⟩
def line (p : Line) : Expr := ⟨p.base,p.slope,p.step⟩
def plus (a b : Expr) : Expr := ⟨a.base+b.base,a.slope+b.slope,a.step+b.step⟩
def sub (a b : Expr) : Expr := ⟨a.base-b.base,a.slope-b.slope,a.step-b.step⟩
def scale (a : Expr) (z : Int) : Expr := ⟨a.base*z,a.slope*z,a.step*z⟩

@[simp] theorem val_lit (a : Int) (u k : Nat) : (lit a).val u k=a := by simp [val,lit]
@[simp] theorem val_line (p : Line) (u k : Nat) : (line p).val u k=(p.val u k : Int) := by
  simp [val,line,Line.val]
@[simp] theorem val_plus (a b : Expr) (u k : Nat) :
    (plus a b).val u k=a.val u k+b.val u k := by simp [val,plus,Int.add_mul]; omega
@[simp] theorem val_sub (a b : Expr) (u k : Nat) :
    (sub a b).val u k=a.val u k-b.val u k := by simp [val,sub,Int.sub_mul]; omega
@[simp] theorem val_scale (a : Expr) (z : Int) (u k : Nat) :
    (scale a z).val u k=a.val u k*z := by
  simp only [scale,val,Int.add_mul,Int.mul_right_comm _ z]

def nonneg (m : Bool) (e : Expr) : Bool :=
  if m && e.step < 0 then 0 ≤ e.base+e.step && 0 ≤ e.slope+e.step
  else 0 ≤ e.base && 0 ≤ e.slope

theorem nonneg_sound {m : Bool} {e : Expr} (h : nonneg m e) {u k : Nat}
    (hk : k < count m u) : 0 ≤ e.val u k := by
  cases m with
  | false =>
    simp [count] at hk
    simp [nonneg] at h
    have := Int.mul_nonneg h.2 (show (0:Int)≤u by omega)
    simp [val,hk]; omega
  | true =>
    simp [count] at hk
    by_cases hs : e.step < 0
    · simp [nonneg,hs] at h
      have h1 := Int.mul_nonneg h.2 (show (0:Int)≤u by omega)
      have h2 := Int.mul_le_mul_of_nonpos_left (show e.step≤0 by omega) (show (k:Int)≤u+1 by omega)
      simp only [Int.add_mul,Int.mul_add,Int.mul_one] at h1 h2
      unfold val; omega
    · simp [nonneg,hs] at h
      have := Int.mul_nonneg h.2 (show (0:Int)≤u by omega)
      have := Int.mul_nonneg (show 0≤e.step by omega) (show (0:Int)≤k by omega)
      unfold val; omega

def same (m : Bool) (a b : Expr) : Bool := nonneg m (sub a b) && nonneg m (sub b a)
theorem same_sound {m : Bool} {a b : Expr} (h : same m a b) {u k : Nat}
    (hk : k < count m u) : a.val u k=b.val u k := by
  simp only [same,Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  have e1 := nonneg_sound h1 hk; have e2 := nonneg_sound h2 hk
  simp only [val_sub] at e1 e2; omega

def red (m : Bool) (a n : Expr) : Option Expr :=
  let e := sub a (scale n (a.base/n.base))
  if nonneg m e && nonneg m (sub (sub n e) (lit 1)) then some e else none
theorem red_sound {m : Bool} {a n e : Expr} (h : red m a n = some e) {u k : Nat}
    (hk : k < count m u) : a.val u k % n.val u k = e.val u k := by
  simp only [red] at h
  split at h
  next hb =>
    cases h
    simp only [Bool.and_eq_true] at hb
    obtain ⟨h1,h2⟩ := hb
    have hl := nonneg_sound h1 hk; have hh := nonneg_sound h2 hk
    let q := a.base/n.base
    let y := (sub a (scale n q)).val u k
    change 0 ≤ y at hl
    have hy : y < n.val u k := by
      dsimp only [y,q]
      simp only [val_sub,val_lit] at hh ⊢; omega
    have heq : a.val u k = y + n.val u k * q := by simp [y]
    change a.val u k % n.val u k = y
    rw [heq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hl hy]
  next => contradiction

def residue (e : Expr) (p : Int) : Option Int :=
  if e.slope%p=0 ∧ e.step%p=0 then some (e.base%p) else none
theorem residue_sound {e : Expr} {p r : Int} (h : residue e p=some r) (u k : Nat) :
    e.val u k % p = r := by
  simp only [residue] at h
  split at h
  next hb =>
    cases h
    obtain ⟨x,hx⟩ := Int.dvd_of_emod_eq_zero hb.1
    obtain ⟨y,hy⟩ := Int.dvd_of_emod_eq_zero hb.2
    simp [val,hx,hy,Int.mul_assoc,Int.add_mul_emod_self_left]
  next => contradiction

def nExpr (b : Nat) : Expr := ⟨2*(b:Int)+64,16,0⟩
def anchor (b : Nat) : Nat → Expr
  | 0 => lit 0
  | 1 => ⟨(firstSize b:Int)+16,4,0⟩
  | 2 => ⟨(b:Int)+32,8,0⟩
  | 3 => ⟨(b:Int)+firstSize b+48,12,0⟩
  | _ => nExpr b
@[simp] theorem nExpr_val (b u k : Nat) : (nExpr b).val u k=(order b u : Int) := by
  simp [val,nExpr,order]; omega
@[simp] theorem anchor_val (b z u k : Nat) : (anchor b z).val u k=origin b u z := by
  unfold anchor
  split <;> simp [origin,val,lit,nExpr,order] <;> omega

end Expr

inductive RuleExpr where
  | fixed
  | swap (shift : Expr) (high : Bool)
  | band (useZ : Bool) (shift : Expr) (i : Fin 4)

private def digitKey (z : Bool) (x : Expr) (m : Bool) : Option Nat :=
  if z then (x.residue 4).map Int.toNat
  else if x.base < 10 then
    if Expr.same m x (.lit x.base) then some x.base.toNat else none
  else if Expr.nonneg m (x.sub (.lit 10)) then
    (x.residue 2).map (fun a => 10+a.toNat)
  else none

def RuleExpr.delta (rule : RuleExpr) (n c : Expr) (m : Bool) : Option Int := do
  match rule with
  | .fixed => return 0
  | .swap shift high =>
    let p ← (c.sub shift).residue 2
    return if p=0 then (if high then -2 else 2) else 0
  | .band z shift i =>
    let x ← Expr.red m (c.sub shift) n
    let key ← digitKey z x m
    return ((Bands.digit z i key).val : Int)-i.val

def RuleExpr.Matches (rule : RuleExpr) (rr : RowRule) (u k : Nat) : Prop :=
  match rule,rr with
  | .fixed,.fixed => True
  | .swap s h,.swap _ s' h' => s.val u k=s' ∧ h=h'
  | .band z s i,.band z' _ s' i' => z=z' ∧ s.val u k=s' ∧ i=i'
  | _,_ => False

private def coreRule (b z j : Nat) : RuleExpr :=
  match slot b z j with
  | .fixed => .fixed
  | .swap _ h off high => .swap ((Expr.anchor b h).plus (.lit off)) high
  | .band useZ _ h off i => .band useZ ((Expr.anchor b h).plus (.lit off)) i

private def bulkRule (x : Expr) (i : Nat) : RuleExpr :=
  if i=1 then .swap x false else if i=3 then .swap x true else .fixed

private def atSite (b : Nat) (m : Bool) : Place → Option (Expr × RuleExpr)
  | .core z j =>
    if z<4 ∧ j<size b z then
      some ((Expr.anchor b z).plus (.lit j),coreRule b z j)
    else none
  | .bulk z i block =>
    let a := Expr.line block
    let x := ((Expr.anchor b z).plus (.lit (size b z))).plus (a.scale 4)
    if z<4 ∧ i<4 ∧ Expr.nonneg m ((⟨3,1,0⟩ : Expr).sub a) then
      some (x.plus (.lit i),bulkRule x i)
    else none

def cellOK (b : Nat) (p : Piece) : Bool :=
  let m := p.track.many
  let c := Expr.line p.track.col
  let n := Expr.nExpr b
  match atSite b m p.site with
  | none => false
  | some (r,rule) =>
    match rule.delta n c m with
    | none => false
    | some d =>
      match Expr.red m ((r.plus c).plus (.lit d)) n with
      | none => false
      | some y => Expr.same m r (.line p.track.row) && Expr.same m y (.line p.track.sym)

private theorem digitKey_sound {z : Bool} {x : Expr} {m : Bool} {key : Nat} {u k : Nat}
    (h : digitKey z x m=some key) (hk : k<count m u) (hx : 0≤x.val u k) (i : Fin 4) :
    Bands.digit z i (x.val u k).toNat = Bands.digit z i key := by
  have res {d : Nat} {r : Int} (e : x.residue d=some r) :
      (x.val u k).toNat % d = r.toNat := by
    have he : (↑((x.val u k).toNat % d) : Int) = r := by
      rw [Int.ofNat_emod, Int.toNat_of_nonneg hx, Expr.residue_sound e]
    simpa only [Int.toNat_ofNat] using congrArg Int.toNat he
  cases z with
  | true =>
    simp only [digitKey,if_true] at h
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some'.mp h
    rw [Intersection.digit_z i (x.val u k).toNat,res (d:=4) hr]
  | false =>
    simp only [digitKey,Bool.false_eq_true,if_false] at h
    split at h
    · split at h
      next H =>
        cases h
        have eq := Expr.same_sound H hk
        simpa using congrArg (fun v : Int => Bands.digit false i v.toNat) eq
      next => contradiction
    · split at h
      next H =>
        have e := Expr.nonneg_sound H hk
        simp only [Expr.val_sub,Expr.val_lit] at e
        obtain ⟨r,hr,rfl⟩ := Option.map_eq_some'.mp h
        rw [Intersection.digit_tail i (x.val u k).toNat (by omega),res (d:=2) hr]
      next => contradiction

private theorem delta_sound {rule : RuleExpr} {n c : Expr} {m : Bool} {d : Int}
    (hd : rule.delta n c m=some d) {u k : Nat} (hk : k<count m u) {rr : RowRule}
    (matchOK : rule.Matches rr u k) (hn : 0<n.val u k) :
    rowDelta (n.val u k) rr (c.val u k)=d := by
  cases rule with
  | fixed =>
    cases rr <;> simp_all [RuleExpr.Matches,RuleExpr.delta,rowDelta]
  | swap s high =>
    cases rr <;> simp only [RuleExpr.Matches] at matchOK
    all_goals try contradiction
    obtain ⟨rfl,rfl⟩ := matchOK
    cases hr : (c.sub s).residue 2 with
    | none => simp [RuleExpr.delta,hr] at hd
    | some residue =>
      have eq := Expr.residue_sound hr u k
      simp [RuleExpr.delta,hr] at hd
      simpa [rowDelta,← Expr.val_sub,eq] using hd
  | band z s i =>
    cases rr <;> simp only [RuleExpr.Matches] at matchOK
    all_goals try contradiction
    obtain ⟨rfl,rfl,rfl⟩ := matchOK
    cases hr : Expr.red m (c.sub s) n with
    | none => simp [RuleExpr.delta,hr] at hd
    | some x =>
      have ex := Expr.red_sound hr hk
      cases hkey : digitKey z x m with
      | none => simp [RuleExpr.delta,hr,hkey] at hd
      | some key =>
        have hx : 0≤x.val u k := ex ▸ Int.emod_nonneg _ (by omega)
        have eq := digitKey_sound hkey hk hx i
        simp [RuleExpr.delta,hr,hkey] at hd
        simpa [rowDelta,← Expr.val_sub,ex,eq] using hd

private theorem site_sound {b : Nat} {m : Bool} {site : Place} {row : Expr} {rule : RuleExpr}
    (h : atSite b m site=some (row,rule)) (u k : Nat) (hk : k<count m u) :
    rule.Matches (rowRule b u (row.val u k)) u k := by
  cases site with
  | core z j =>
    simp only [atSite] at h
    split at h
    next H =>
      cases h
      simp only [Expr.val_plus,Expr.anchor_val,Expr.val_lit,rowRule_core _ _ _ _ H.1 H.2]
      unfold coreRule coreRow
      cases slot b z j <;> simp [RuleExpr.Matches]
    next => contradiction
  | bulk z i block =>
    simp only [atSite] at h
    split at h
    next H =>
      cases h
      have hblock := Expr.nonneg_sound H.2.2 hk
      simp only [Expr.val_sub,Expr.val_line] at hblock
      change 0 ≤ 3+1*(u:Int)+0*k-(block.val u k : Int) at hblock
      have hlt : block.val u k<u+4 := by
        omega
      simp only [Expr.val_plus,Expr.val_lit,Expr.anchor_val,Expr.val_scale,Expr.val_line]
      rw [Int.mul_comm (block.val u k : Int) 4,rowRule_bulk _ _ _ _ _ H.1 hlt H.2.1]
      unfold bulkRule bulkRow
      by_cases h1 : i=1 <;> by_cases h3 : i=3 <;> simp [h1,h3,RuleExpr.Matches,Int.mul_comm]
    next => contradiction

/-- A passing segment agrees with the actual square at all indices and orders. -/
theorem cellOK_sound {b : Nat} {p : Piece} (h : cellOK b p) (u k : Nat)
    (hk : k < count p.track.many u) (r c : Fin (order b u))
    (hr : r.val = p.track.row.val u k) (hc : c.val = p.track.col.val u k) :
    square b u r c = p.track.sym.val u k := by
  cases hs : atSite b p.track.many p.site with
  | none => simp [cellOK,hs] at h
  | some pair =>
    obtain ⟨row,rule⟩ := pair
    cases hd : rule.delta (Expr.nExpr b) (Expr.line p.track.col) p.track.many with
    | none => simp [cellOK,hs,hd] at h
    | some d =>
      cases hy : Expr.red p.track.many ((row.plus (.line p.track.col)).plus (.lit d)) (Expr.nExpr b) with
      | none => simp [cellOK,hs,hd,hy] at h
      | some y =>
        simp only [cellOK,hs,hd,hy,Bool.and_eq_true] at h
        have er := Expr.same_sound h.1 hk
        have ey := Expr.same_sound h.2 hk
        have m := site_sound hs u k hk
        have ed := delta_sound hd hk m (by simp [order]; omega)
        have es := Expr.red_sound hy hk
        simp only [Expr.nExpr_val,Expr.val_line,Expr.val_plus,Expr.val_lit] at er ey ed es
        rw [← hr] at er
        rw [← hc,er] at ed es
        simp only [square,displacement,ed]
        rw [es,ey]
        simp

end LatinExtension.Tracks
