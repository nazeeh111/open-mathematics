import BandGap

/-! A step with two separated gaps. Both prescribed heights at each
end exhaust the height. Three intervening rectangles suffice. -/
namespace PalletLoading.Fronts

variable {a b H x c d e l f k B y q r z : ℕ}

def conductor (a b : ℕ) := (a-1)*(b-1)

theorem small_sum (ha : 0<a) (hb : 0<b) :
    conductor a b +a+b=a*b+1 := by
  have g : (a-1+1)*(b-1+1)+1=(a-1)*(b-1)+(a-1+1)+(b-1+1) := by ring
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at g
  exact g.symm

theorem fill_level (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (ge : conductor a b ≤ z) : ∃ i j, i+j=z ∧ a ∣ i ∧ b ∣ j := by
  let w := Nat.chineseRemainder cop z 0
  let j := w.val
  have q : j<a*b := Nat.chineseRemainder_lt_mul cop z 0 ha.ne' hb.ne'
  have u : j ≡ z [MOD a] := w.property.1
  have v : b∣j := Nat.dvd_of_mod_eq_zero ((show j%b=0%b from w.property.2).trans (Nat.zero_mod _))
  have small : j≤z := by
    by_contra! big
    have a1 := Nat.le_of_dvd (show 0<j-z by omega) ((Nat.modEq_iff_dvd' big.le).mp u.symm)
    have a2 := Nat.le_of_dvd (show 0<a*b-j by omega)
      (Nat.dvd_sub (dvd_mul_left b a) v)
    have := small_sum ha hb
    omega
  exact ⟨z-j,j,Nat.sub_add_cancel small,(Nat.modEq_iff_dvd' small).mp u,v⟩

theorem over_two (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (ge : conductor a b ≤ z) (x : ℕ) :
    Span a b (col x z) (col (x+2*(a*b)) z) 0 := by
  obtain ⟨i,j,rfl,ai,bj⟩ := fill_level ha hb cop ge
  have left := Span.rect (a:=a) (b:=b) (x:=x) (h:=i) (w:=2*(a*b))
    (Or.inr ⟨dvd_mul_of_dvd_right (dvd_mul_left b a) 2,ai⟩) rfl
  have right := Span.rect (a:=a) (b:=b) (x:=x) (h:=j) (w:=2*(a*b))
    (Or.inl ⟨dvd_mul_of_dvd_right (dvd_mul_right a b) 2,bj⟩) rfl
  rw [←join_col,←join_col]
  exact left.stack right

theorem separated_gap (ha : 0<a) (hab : a<b) (cop : a.Coprime b)
    (cc : c≤b) (high : a*b+2*conductor a b≤H)
    (old : e+l=H) (new : f+k=H) (cost : f+l+d=H+a*b)
    (left : l+a+b≤2*(a*b)) (right : f+a+b≤2*(a*b)) (x : ℕ) :
    Span a b (col x e ++ col (x+c) l)
      (col (x+2*(a*b)) f ++ col (x+2*(a*b)+c) k) (c*d) := by
  have hb : 0<b := by omega
  let u := conductor a b
  let p := a*b
  let v := H-u-p
  have ug : u+a+b=p+1 := small_sum ha hb
  change p+2*u≤H at high
  change l+a+b≤2*p at left
  change f+a+b≤2*p at right
  change f+l+d=H+p at cost
  have ub : u≤v := by dsimp [v];omega
  have top : u+p+v=H := by dsimp [v];omega
  have cp : c≤p := le_trans cc
    (by simpa only [one_mul] using Nat.mul_le_mul_right b (show 1≤a from ha))
  have a1 := over_two ha hb cop (z:=u) le_rfl x
  have a2 := Span.free (h:=p) ha hb cop (dvd_refl _)
    (show x+c+p≤x+2*p by omega)
  have a3 := over_two ha hb cop ub (x+c)
  have middle := (a1.stack a2).stack a3
  rw [show x+c+2*(a*b)=x+2*p+c by dsimp [p];omega] at middle
  change Span a b ((col x u ++ col (x+c) p) ++ col (x+c) v)
    ((col (x+2*p) u ++ col (x+2*p) p) ++ col (x+2*p+c) v) 0 at middle
  rw [List.append_assoc,join_col (x+c),join_col (x+2*p)] at middle
  have inGap := rect_gap (a:=a) (b:=b) (x:=x) (c:=c)
    (show e-u≤e by omega) (show e≤H by omega)
  rw [show H-e=l by omega,show e-(e-u)=u by omega,show H-u=p+v by omega] at inGap
  have outGap := rect_gap (a:=a) (b:=b) (x:=x+2*p) (c:=c)
    (show u+p-f≤u+p by omega) (show u+p≤H by omega)
  rw [show H-(u+p)=v by omega,show u+p-(u+p-f)=f by omega,show H-f=k by omega] at outGap
  have sol := inGap.next (middle.concat outGap)
  rw [← mul_add,show e-u+(u+p-f)=d by omega] at sol
  exact sol

#print axioms separated_gap
theorem direct (r : Bool) {I : Bands} (fit : I.fits a b)
    (bb : a*b ∣ B) (ce : x ≡ y [MOD b]) (de : x ≡ y [MOD a])
    (ph : q ≡ x+c [MOD b]) (pv : q ≡ x [MOD a])
    (h1 : Lead r (B+x%b) y 0) (v1 : Lead r (B+x%a) q 0)
    (h2 : Lead r (B+(x+c)%b) q 0) (v2 : Lead r (B+(x+c)%a) (y+c) 0)
    (h3 : Lead r q (y+c) 0) (v3 : Lead r q y 0) :
    Link r a b (I.anchor a b B x c 0) (col y I.early ++ col (y+c) I.late) := by
  have ma := phase_mod (dvd_trans (dvd_mul_right a b) bb)
  have mb := phase_mod (dvd_trans (dvd_mul_left b a) bb)
  obtain ⟨he,hl,ve,vl⟩ := fit
  have u := Link.wide he h1 ((mb _).trans ce)
  have p := Link.wide hl h2 ((mb _).trans ph.symm)
  have t := Link.tall ve v1 ((ma _).trans pv.symm)
  have w := Link.tall vl v2 ((ma _).trans (de.add_right _))
  have cross := p.above t
  rw [flat_swap q I.hl I.ve] at cross
  have first := (u.above cross).above w
  have final := ((Link.same (col y I.he)).above (Link.tall ve v3 (pv.trans de))).above
    ((Link.wide hl h3 (ph.trans (ce.add_right c))).above (Link.same (col (y+c) I.vl)))
  simp only [Bands.anchor,Bands.early,Bands.late,← join_col,List.append_assoc,
    show col B 0=[] by rfl,List.append_nil] at first final ⊢
  exact first.next final

theorem second_bridge {I J : Bands} (ha : 0<a) (hab : a<b)
    (cop : a.Coprime b) (bb : a*b ∣ B) (cc : c≤b) (hr : r<a*b)
    (high : a*b+2*conductor a b≤H)
    (li : I.fits a b) (ri : J.fits a b)
    (old : I.early+I.late=H) (new : J.early+J.late=H)
    (cost : J.early+I.late+d=H+a*b)
    (left : I.late+a+b≤2*(a*b)) (right : J.early+a+b≤2*(a*b)) :
    let x:=B+3*(a*b)+r
    Span a b (I.anchor a b B x c 0)
      (J.anchor a b (B+7*(a*b)) x c 0) (c*d) := by
  let p := a*b
  let x := B+3*p+r
  let y := B+2*p+r
  let q := (Nat.chineseRemainder cop x (x+c)).val
  have hb : 0<b := by omega
  have lim : q<p := Nat.chineseRemainder_lt_mul cop x (x+c) ha.ne' hb.ne'
  have qa : q ≡ x [MOD a] := (Nat.chineseRemainder cop x (x+c)).property.1
  have qb : q ≡ x+c [MOD b] := (Nat.chineseRemainder cop x (x+c)).property.2
  have da : a∣p := dvd_mul_right _ _
  have db : b∣p := dvd_mul_left _ _
  have db1 : p∣B+6*p := dvd_add bb (dvd_mul_left _ _)
  have db2 : p∣B+7*p := dvd_add bb (dvd_mul_left _ _)
  have lo {m : ℕ} (dd : m∣p) : x ≡ y [MOD m] := by
    rw [show x=p+y by dsimp [x,y];omega]
    exact extra_mod dd y
  have up {m : ℕ} (dd : m∣p) : x ≡ y+2*p [MOD m] := by
    rw [show y+2*p=p+x by dsimp [x,y];omega]
    exact (extra_mod dd x).symm
  have aa : x%a≤q := by rw [show x%a=q%a from qa.symm];exact Nat.mod_le ..
  have zz : (x+c)%b≤q := by rw [show (x+c)%b=q%b from qb.symm];exact Nat.mod_le ..
  have small : b≤p := by simpa only [one_mul] using Nat.mul_le_mul_right b (show 1≤a from ha)
  have xa := Nat.mod_lt x ha
  have xb := Nat.mod_lt x hb
  have ya := Nat.mod_lt (x+c) ha
  have yb := Nat.mod_lt (x+c) hb
  change r<p at hr
  have m1 := direct (c:=c) false li bb (lo db) (lo da)
    ((extra_mod (dvd_trans db bb) q).trans qb)
    ((extra_mod (dvd_trans da bb) q).trans qa)
  have m2 := direct (c:=c) true ri db2 (up db) (up da)
    ((extra_mod (dvd_trans db db1) q).trans qb)
    ((extra_mod (dvd_trans da db1) q).trans qa)
  have u1 : Span a b (I.anchor a b B x c 0)
      (col y I.early ++ col (y+c) I.late) 0 := by
    apply m1 <;> simp only [Lead,Bool.false_eq_true,if_false,y] <;> omega
  have u2 : Span a b (col (y+2*p) J.early ++ col (y+2*p+c) J.late)
      (J.anchor a b (B+7*p) x c 0) 0 := by
    apply m2 <;> simp only [Lead,if_true,y] <;> omega
  exact (u1.concat (separated_gap ha hab cop cc high old new cost left right y)).finish u2

#print axioms second_bridge
end PalletLoading.Fronts
