import FamilySquare
import FinitePerm

namespace LatinExtension.Family

private def bitOffset (high : Bool) : Nat := if high then 2 else 0

private def goodSlot (b z j : Nat) : Prop :=
  match slot b z j with
  | .fixed => True
  | .swap base h off high =>
    j = base + bitOffset high ∧ ∀ v : Bool, base + bitOffset v < size b z ∧
      slot b z (base+bitOffset v) = .swap base h off v
  | .band useZ base h off i =>
    j = base+i.val ∧ (useZ = true → b%2=0) ∧ ∀ e : Fin 4, base+e.val < size b z ∧
      slot b z (base+e.val) = .band useZ base h off e

private instance (b z j : Nat) : Decidable (goodSlot b z j) := by
  unfold goodSlot
  split <;> infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem slots_ok (b : Nat) (hb : Supported b) :
    ∀ (z : Fin 4) (j : Fin (size b z.val)), goodSlot b z j := by
  rcases hb with h|h|h|h|h|h|h|h <;> subst b <;> decide

private theorem within_zone (b u z : Nat) (hz : z < 4) :
    0 ≤ origin b u z ∧ origin b u (z+1) ≤ order b u := by
  have := firstSize_le b
  match z with
  | 0 | 1 | 2 | 3 => simp [origin,order] <;> omega

private def ValidRow (b u : Nat) (r : Int) : Prop := 0 ≤ r ∧ r < order b u

private def goodRule (b u : Nat) (y : Int) : RowRule → Prop
  | .fixed => True
  | .swap base shift high =>
    y = base + (bitOffset high : Int) ∧ ∀ v : Bool,
      ValidRow b u (base + (bitOffset v : Int)) ∧
      rowRule b u (base + (bitOffset v : Int)) = .swap base shift v
  | .band useZ base shift i =>
    y = base+i.val ∧ (useZ = true → order b u % 4=0) ∧ ∀ e : Fin 4,
      ValidRow b u (base + (e.val : Int)) ∧
      rowRule b u (base + (e.val : Int)) = .band useZ base shift e

private theorem rules_ok (b u : Nat) (hb : Supported b) (y : Int) (hy : ValidRow b u y) :
    goodRule b u y (rowRule b u y) := by
  rcases row_cases b u y hy.1 hy.2 with ⟨z,j,hz,hj,rfl⟩ | ⟨z,k,i,hz,hk,hi,rfl⟩
  · rw [rowRule_core b u z j hz hj]
    have hg := slots_ok b hb ⟨z,hz⟩ ⟨j,hj⟩
    change goodSlot b z j at hg
    have hv := within_zone b u z hz
    rw [next_origin b u z hz] at hv
    unfold coreRow
    cases hs : slot b z j with
    | fixed => trivial
    | swap base h off high =>
      simp only [goodSlot,hs] at hg
      refine ⟨by rw [hg.1]; simp [Int.add_assoc], ?_⟩
      intro v
      obtain ⟨hlt,hs'⟩ := hg.2 v
      have hloc : origin b u z + base + (bitOffset v : Int) = origin b u z + (↑(base+bitOffset v) : Int) := by omega
      rw [hloc]
      exact ⟨⟨by omega,by omega⟩,by rw [rowRule_core _ _ _ _ hz hlt]; simp [coreRow,hs']⟩
    | band useZ base h off i =>
      simp only [goodSlot,hs] at hg
      refine ⟨by rw [hg.1]; simp [Int.add_assoc], fun hZ => ?_, ?_⟩
      · have := hg.2.1 hZ
        unfold order
        omega
      intro e
      obtain ⟨hlt,hs'⟩ := hg.2.2 e
      have hloc : origin b u z + base + (e.val : Int) = origin b u z + (↑(base+e.val) : Int) := by omega
      rw [hloc]
      exact ⟨⟨by omega,by omega⟩,by rw [rowRule_core _ _ _ _ hz hlt]; simp [coreRow,hs']⟩
  · rw [rowRule_bulk _ _ _ _ _ hz hk hi]
    let x := origin b u z + size b z + 4*(k:Int)
    have hv := within_zone b u z hz
    rw [next_origin b u z hz] at hv
    have h0 : 0 ≤ x := by dsimp [x]; omega
    have hn : x + 3 < order b u := by dsimp [x]; omega
    have closed (v : Bool) : ValidRow b u (x+1+ (bitOffset v : Int)) ∧
        rowRule b u (x+1+(bitOffset v : Int)) = .swap (x+1) x v := by
      cases v with
      | false =>
        change (0≤x+1+0 ∧ x+1+0 < order b u) ∧ rowRule b u (x+1+0) = _
        simp only [Int.add_zero]
        exact ⟨⟨by omega,by omega⟩,rowRule_bulk b u z k 1 hz hk (by decide)⟩
      | true =>
        change (0≤x+1+2 ∧ x+1+2 < order b u) ∧ rowRule b u (x+1+2) = _
        rw [show x+1+2=x+3 by omega]
        exact ⟨⟨by omega,by omega⟩,rowRule_bulk b u z k 3 hz hk (by decide)⟩
    change goodRule b u (x + i) (bulkRow x i)
    match i with
    | 0 | 2 => trivial
    | 1 => exact ⟨by simp [bitOffset],closed⟩
    | 3 => exact ⟨by simp [bitOffset]; omega,closed⟩

private theorem cong_shift {a b n : Int} (s : Int) (h : a%n=b%n) :
    (a+s)%n=(b+s)%n := by
  rw [Int.add_emod,Int.add_emod b,h]

private theorem cong_unshift {a b n : Int} (s : Int) (h : (a+s)%n=(b+s)%n) :
    a%n=b%n := by
  simpa only [Int.add_neg_cancel_right] using cong_shift (-s) h

private theorem digit_row_inj (n : Nat) (hn : 16 ≤ n) (even : n%2=0)
    (useZ : Bool) (four : useZ=true → n%4=0) (i : Fin 4) (a b : Fin n)
    (h : (a.val+(Bands.digit useZ i a.val).val)%n = (b.val+(Bands.digit useZ i b.val).val)%n) :
    a=b := by
  let z : Fin n := ⟨_,Nat.mod_lt (b.val+(Bands.digit useZ i b.val).val) (by omega)⟩
  obtain ⟨c,_,hc⟩ := Bands.uniqueColumn useZ hn even four i z
  exact (hc a h).trans (hc b rfl).symm

/-- Reindex any signed column into the cyclic range of the square. -/
private def wrap (n : Nat) (hn : 0<n) (x : Int) : Fin n :=
  ⟨(x%n).toNat, by have := Int.emod_lt_of_pos x (show (0:Int)<n by omega); omega⟩

private theorem wrap_eq (n : Nat) (hn : 0<n) (x : Int) :
    ((wrap n hn x).val : Int) = x%n := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem row_injective (b u : Nat) (hb : Supported b) (r : Fin (order b u))
    (a d : Fin (order b u)) (had : square b u r a = square b u r d) : a=d := by
  let n := order b u
  have hn : 16 ≤ n := by dsimp [n,order]; omega
  have even : n%2=0 := by dsimp [n,order]; omega
  have even' : (2:Int) ∣ (n:Int) := Int.dvd_of_emod_eq_zero (by omega)
  have ha := a.isLt; have hd := d.isLt; have hr := r.isLt
  change a.val < n at ha; change d.val < n at hd
  let x : Int := a.val
  let w : Int := d.val
  let rr : Int := r.val
  let rule := rowRule b u rr
  have hg := rules_ok b u hb rr ⟨by dsimp [rr]; omega,by dsimp [rr]; omega⟩
  change goodRule b u rr rule at hg
  have had' : (x+rowDelta n rule x)%n = (w+rowDelta n rule w)%n := by
    apply cong_unshift rr
    have h1 := Int.emod_nonneg (rr+x+rowDelta n rule x) (show (n:Int)≠0 by omega)
    have h2 := Int.emod_nonneg (rr+w+rowDelta n rule w) (show (n:Int)≠0 by omega)
    change ((rr+x+rowDelta n rule x)%n).toNat = ((rr+w+rowDelta n rule w)%n).toNat at had
    rw [show x+rowDelta n rule x+rr = rr+x+rowDelta n rule x by omega,
        show w+rowDelta n rule w+rr = rr+w+rowDelta n rule w by omega]
    omega
  have hx : 0 ≤ x ∧ x<n := by dsimp [x]; omega
  have hw : 0 ≤ w ∧ w<n := by dsimp [w]; omega
  suffices x%n=w%n by
    rw [Int.emod_eq_of_lt hx.1 hx.2,Int.emod_eq_of_lt hw.1 hw.2] at this
    apply Fin.ext
    dsimp [x,w] at this
    omega
  cases H : rule with
  | fixed => simpa [H,rowDelta] using had'
  | swap base shift high =>
    rw [H] at had'
    have sameParity := congrArg (fun a : Int => a%2) had'
    simp only [Int.emod_emod_of_dvd _ even'] at sameParity
    by_cases p : (x-shift)%2=0 <;> by_cases q : (w-shift)%2=0 <;>
      simp [rowDelta,p,q] at had' sameParity
    · exact cong_unshift _ had'
    · cases high <;> simp_all <;> omega
    · cases high <;> simp_all <;> omega
    · exact had'
  | band useZ base shift i =>
    rw [H] at hg had'
    let A := wrap n (by omega) (x-shift)
    let B := wrap n (by omega) (w-shift)
    let da : Int := (Bands.digit useZ i A.val).val
    let db : Int := (Bands.digit useZ i B.val).val
    change (x+(da-i.val))%n=(w+(db-i.val))%n at had'
    have hshift := cong_shift ((i.val:Int)-shift) had'
    rw [show x+(da-i.val)+(i.val-shift)=x-shift+da by omega,
        show w+(db-i.val)+(i.val-shift)=w-shift+db by omega] at hshift
    have ea := wrap_eq n (by omega) (x-shift)
    have eb := wrap_eq n (by omega) (w-shift)
    change (A.val:Int) = (x-shift)%n at ea
    change (B.val:Int) = (w-shift)%n at eb
    have hnorm (t v k : Int) (ht : v=t%n) : (v+k)%n=(t+k)%n := by
      rw [ht,Int.emod_add_emod]
    have heq := (hnorm _ _ da ea).trans (hshift.trans (hnorm _ _ db eb).symm)
    have hnateq : (A.val+(Bands.digit useZ i A.val).val)%n=(B.val+(Bands.digit useZ i B.val).val)%n := by
      apply Int.ofNat_inj.mp
      simpa only [Int.ofNat_emod,Int.natCast_add] using heq
    have hab := digit_row_inj n hn even useZ hg.2.1 i A B hnateq
    have hcol : (x-shift)%n=(w-shift)%n := ea.symm.trans ((congrArg (fun a : Fin n => (a.val:Int)) hab).trans eb)
    simpa only [Int.sub_add_cancel] using cong_shift shift hcol

private theorem digit_onto (useZ : Bool) (k : Nat) (e : Fin 4) :
    ∃ i : Fin 4, Bands.digit useZ i k = e := by
  have hall : ∀ i : Fin 4, i ∈ ([0,1,2,3] : List (Fin 4)) := by decide
  have hm := (Bands.columnPermutation useZ k).mem_iff.mpr (hall e)
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
  exact ⟨i,hi⟩

private theorem column_preimage (b u : Nat) (hb : Supported b) (c y : Int) (hy : ValidRow b u y) :
    ∃ r : Int, ValidRow b u r ∧ r + displacement b u r c = y := by
  have hg := rules_ok b u hb y hy
  cases H : rowRule b u y with
  | fixed => exact ⟨y,hy,by simp [displacement,H,rowDelta]⟩
  | swap base shift high =>
    rw [H] at hg
    by_cases h : (c-shift)%2 = 0
    · obtain ⟨hr,eq⟩ := hg.2 (!high)
      refine ⟨_,hr,?_⟩
      rw [displacement,eq,rowDelta,if_pos h,hg.1]
      cases high <;> simp [bitOffset] <;> omega
    · exact ⟨y,hy,by simp [displacement,H,rowDelta,h]⟩
  | band useZ base shift e =>
    rw [H] at hg
    obtain ⟨i,he⟩ := digit_onto useZ ((c-shift)%(order b u : Int)).toNat e
    obtain ⟨hr,eq⟩ := hg.2.2 i
    refine ⟨_,hr,?_⟩
    rw [displacement,eq,rowDelta,he,hg.1]
    omega

/-- Every row and every column of the four-zone square is a permutation. -/
theorem isLatin (b u : Nat) (hb : Supported b) : LatinCert.IsLatin (square b u) := by
  let n := order b u
  have hn : 0 < n := by dsimp [n,order]; omega
  constructor
  · intro r
    apply LatinCert.perm_of_injective _ _ (row_injective b u hb r)
    intro c
    change ((_ : Int) % (n:Int)).toNat < n
    have := Int.emod_lt_of_pos ((r.val:Int)+c.val+displacement b u r.val c.val) (show (0:Int)<n by omega)
    omega
  · intro c
    apply LatinCert.perm_of_surjective
    intro z
    let y := ((z.val : Int) - c.val)%n
    have hy : ValidRow b u y := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    obtain ⟨r,hr,he⟩ := column_preimage b u hb c.val y hy
    let a : Fin n := ⟨r.toNat,by have := hr.2; omega⟩
    refine ⟨a,?_⟩
    have er : (a.val:Int) = r := Int.toNat_of_nonneg hr.1
    change (((a.val : Int) + c.val + displacement b u a.val c.val) % n).toNat=z.val
    rw [er,show r+c.val+displacement b u r c.val = y+c.val by omega]
    dsimp [y]
    rw [Int.emod_add_emod, Int.sub_add_cancel, Int.emod_eq_of_lt (by omega) (by exact_mod_cast z.isLt)]
    simp

#print axioms isLatin

end LatinExtension.Family
