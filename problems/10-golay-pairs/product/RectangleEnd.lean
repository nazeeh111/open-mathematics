import RectangleOffset
import Mathlib.Algebra.BigOperators.Intervals

/-! Concluding the odd-side obstruction from the two reflected mask equations.
The even side is 2*r; q denotes its last index. -/
namespace OddRectangle
open Polynomial
noncomputable section
set_option maxHeartbeats 2000000
local notation "F" => ZMod 2

theorem sum_at_one {K : Type*} [CommRing K] (w : K[X]) (q : ℕ) (e : w.natDegree≤q) :
    eval 1 w=∑ i ∈ Finset.range (q+1), w.coeff i := by
  rw [eval_eq_sum_range]
  simp only [one_pow,mul_one]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro x _ h
  exact coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range] at h; omega)

theorem mask_sum {q c : ℕ} {s sx : Box} (ho : q%2=1)
    (hs : s.natDegree≤q)
    (rs : ∀ l, sx.coeff l=reflect (2*c) (s.coeff l))
    (ms : ∀ l, l≤q → s.coeff (q-l)+sx.coeff l=interval (2*c+1))
    (i : ℕ) :
    (eval 1 s).coeff i=(eval 1 s).coeff (revAt (2*c) i) := by
  rw [sum_at_one s q hs,finset_sum_coeff,finset_sum_coeff]
  have egg (l : ℕ) (hl : l∈Finset.range (q+1)) :
      (s.coeff (q+1-1-l)).coeff i+(s.coeff l).coeff (revAt (2*c) i)=
      (interval (2*c+1)).coeff i := by
    rw [←coeff_reflect,←rs,←coeff_add,Nat.add_sub_cancel,ms l (by have z:=Finset.mem_range.mp hl; omega)]
  have h:=Finset.sum_congr rfl egg
  have d : ((q+1 : ℕ):F)=0 := by
    rw [show q+1=2*(q/2+1) by omega,Nat.cast_mul,Nat.cast_ofNat,two,zero_mul]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      d,zero_mul,Finset.sum_range_reflect (fun k => (s.coeff k).coeff i)] at h
  simpa using toggle two h

theorem interval_even (r : ℕ) :
    interval (2*r)=(1+X)*(interval r)^2 := by
  have e : (1+X:R)≠0 := by
    intro h
    have t:=congrArg (fun z : R => z.coeff 0) h
    simp at t
  apply mul_left_cancel₀ e
  rw [geometric,←mul_assoc,←sq,←mul_pow,geometric,show 2*r=r*2 by omega,pow_mul]
  calc
    _ = 1+(X^r+X^r)+(X^r)^2 := by rw [cancel twoR,add_zero]
    _ = _ := by ring

theorem get_centre {s t sx tx v vx : Box} {c q : ℕ}
    (rec : Rectangle c q s t sx tx v vx) (ho : q%2=1) :
    eval 1 s=X^c ∧ eval 1 t=X^c := by
  have ev : eval 1 (rise (interval (q+1))*v)=0 := by
    rw [eval_mul,show q+1=2*(q/2+1) by omega,interval_even,rise,Polynomial.map_mul,eval_mul]
    simp [cancel twoR]
  apply eval_product rec.prod ev
  have e:=congrArg (eval 1) rec.prod
  simp only [eval_add,eval_mul,ev,mul_zero,zero_add,eval_C,eval_pow,eval_X,one_pow,mul_one] at e
  have nz : eval 1 s * eval 1 t ≠ 0 := by rw [e]; exact pow_ne_zero _ X_ne_zero
  have degree:=congrArg natDegree e
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),natDegree_X_pow] at degree
  have h:=mask_sum ho rec.topS rec.reflectS rec.maskS (eval 1 s).natDegree
  rwa [revAt_le (show (eval 1 s).natDegree ≤ 2*c by omega)] at h

theorem eval_flip (w : R) (d : ℕ) (hw : w.natDegree ≤ d) :
    eval 1 (reflect d w)=eval 1 w := by
  have deg : (reflect d w).natDegree≤d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_reflect,show revAt d i=i by simp [revAt,not_le_of_gt hi]]
    exact coeff_eq_zero_of_natDegree_lt (hw.trans_lt hi)
  rw [sum_at_one _ d deg,sum_at_one _ d hw]
  conv => rhs; rw [← Finset.sum_range_reflect (fun i => w.coeff i)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have r:=Finset.mem_range.mp hi
  rw [coeff_reflect,revAt_le (show i≤d by omega),Nat.add_sub_cancel]

theorem at_rise (k : R) : atOne (rise k) = k := by
  ext i
  rw [atOne,coeff_map,rise,coeff_map,coe_evalRingHom,eval_C]

theorem big_side {s t sx tx v vx : Box} {c r : ℕ}
    (rec : Rectangle c (2*r-1) s t sx tx v vx) (hc : 0<c) (hr : 1<r) : False := by
  have odd : (2*r-1)%2=1 := by omega
  have w:=get_centre rec odd
  have alt:=offset_cases rec hc odd w.1 w.2
  have same : atOne sx=atOne s := by
    ext i
    rw [atOne,atOne,coeff_map,coeff_map,rec.reflectS,coe_evalRingHom,eval_flip _ _ (rec.wideS i)]
  have rise_eq : atOne t+atOne s=0 ∨ atOne t+atOne s=interval (2*r) := by
    rw [←same]
    rcases alt with h|h
    · left
      simpa [atOne,Polynomial.map_add] using congrArg atOne h
    · right
      have z:=congrArg atOne h
      have e : ∀ a b, atOne (a*b)=atOne a*atOne b :=
        fun a b => Polynomial.map_mul _
      have u : atOne (C (interval (2*c+1)))=1 := by
        rw [atOne,Polynomial.map_C,coe_evalRingHom,interval_one,map_one]
      rw [e,u,one_mul,at_rise,show 2*r-1+1=2*r by omega] at z
      exact (Polynomial.map_add _).symm.trans z
  have a:=congrArg atOne rec.prod
  have rel : atOne s*atOne t=interval (2*r)*atOne v+X^(2*r-1) := by
    have ew:=at_rise (interval (2*r))
    unfold atOne at a ew
    simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,coe_evalRingHom,interval_one,eval_pow,eval_X,
      one_pow,map_one,one_mul,ew,show 2*r-1+1=2*r by omega] at a
    exact a
  rcases rise_eq with h|h
  · rw [toggle twoR h,zero_add,interval_even] at rel
    apply double_root (atOne s) ((1+X)*atOne v) r hr
    rw [rel]; ring
  · rw [toggle twoR h,mul_add] at rel
    apply double_root (atOne s) ((1+X)*(atOne v+atOne s)) r hr
    calc
      _ = atOne s*interval (2*r)+(interval (2*r)*atOne v+X^(2*r-1)) := by
        rw [←rel,←add_assoc,cancel twoR,zero_add]
      _ = _ := by rw [interval_even];ring


private theorem extreme (f g : Box) (hf : f.coeff 2=0) (hg : g.coeff 2=0)
    (j : ℕ) (hj : j≤1) :
    (f*g).coeff (2*j)=f.coeff j*g.coeff j := by
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
    simp [coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ,hf,hg]

theorem short_side {s t sx tx v vx : Box} {c : ℕ}
    (rec : Rectangle c 1 s t sx tx v vx) (hc : 0<c) : False := by
  have w:=get_centre rec (by decide)
  have combined : s.coeff 0+s.coeff 1=X^c := by
    have r:=w.1
    rw [sum_at_one s 1 rec.topS] at r
    simpa [Finset.sum_range_succ] using r
  have alt:=offset_cases rec hc (by decide) w.1 w.2
  have normalized : ∃ b : Box, intersect s sx b ∧
      s*sx=C (interval (2*c+1))*(rise (interval 2)*b)+C (X^(2*c):R)*X^1 := by
    rcases alt with h|h
    · have same : t=sx := by simpa using toggle twoB h
      exact ⟨v,same ▸ rec.both,by rw [←same]; exact rec.prod⟩
    · have same := toggle twoB (show sx+t=C (interval (2*c+1))*rise (interval 2)
        by rwa [add_comm])
      refine ⟨v+s,?_,?_⟩
      · intro l i
        rw [coeff_add,coeff_add,rec.both,same,coeff_add,coeff_add,coeff_C_mul,
          rise,coeff_map,coeff_mul_C,coeff_interval,coeff_interval]
        by_cases a : l<2
        · by_cases b : i<2*c+1
          · rw [if_pos a,if_pos b,one_mul,mul_add,mul_one,add_comm]
          · rw [coeff_eq_zero_of_natDegree_lt ((rec.wideS l).trans_lt
                (show 2*c < i by omega))]
            ring
        · have ec := coeff_eq_zero_of_natDegree_lt (rec.topS.trans_lt (by omega : 1<l))
          rw [ec,coeff_zero];ring
      · rw [same,mul_add,rec.prod];ring
  obtain ⟨b,common,product⟩ := normalized
  have refl (j : ℕ) (hj : j≤1) :
      s.coeff j+sx.coeff j=interval (2*c+1)+X^c := by
    have d:=rec.maskS j hj
    have e : s.coeff j+s.coeff (1-j)=X^c := by
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · exact combined
      · exact (add_comm _ _).trans combined
    rw [←d,←e]
    calc
      _ = s.coeff j+sx.coeff j+(s.coeff (1-j)+s.coeff (1-j)) := by rw [cancel twoR,add_zero]
      _ = _ := by ac_rfl
  obtain ⟨j,hj,zero⟩ : ∃ j : ℕ, j≤1 ∧ (s.coeff j).coeff c=0 := by
    rcases single ((s.coeff 0).coeff c) with h|h
    · exact ⟨0,by omega,h⟩
    · refine ⟨1,le_rfl,?_⟩
      have t:=congrArg (fun f : R => f.coeff c) combined
      dsimp only at t
      rw [coeff_add,coeff_X_pow,if_pos rfl,h] at t
      exact add_left_cancel (t.trans (add_zero 1).symm)
  have b0 : b.coeff j=0 := by
    ext i
    rw [coeff_zero,common]
    by_cases hi : i≤2*c
    · by_cases centre : i=c
      · rw [centre,zero,zero_mul]
      · have m:=congrArg (fun z : R => z.coeff i) (refl j hj)
        dsimp only at m
        rw [coeff_add,coeff_add,coeff_interval,coeff_X_pow,if_neg centre,
          if_pos (by omega),add_zero] at m
        rcases single ((s.coeff j).coeff i) with z|z
        · rw [z,zero_mul]
        · rw [z] at m
          rw [add_left_cancel (m.trans (add_zero 1).symm),mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt ((rec.wideS j).trans_lt (show 2*c < i by omega)),
        zero_mul]
  have s2 : s.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (rec.topS.trans_lt (by omega))
  have x2 : sx.coeff 2=0 := by
    rw [rec.reflectS,s2];ext; rw [coeff_reflect,coeff_zero,coeff_zero]
  have b2 : b.coeff 2=0 := by
    ext; rw [common,s2,coeff_zero,zero_mul]
  have r2 : (rise (interval 2)).coeff 2=0 := by
    rw [rise,coeff_map,coeff_interval,if_neg (by omega),map_zero]
  have z:=congrArg (fun w : Box => w.coeff (2*j)) product
  dsimp only at z
  rw [extreme s sx s2 x2 j hj,coeff_add,coeff_C_mul,
      extreme _ _ r2 b2 j hj,coeff_C_mul_X_pow,if_neg (by omega),b0,
      mul_zero,mul_zero,add_zero] at z
  have inv : reflect (2*c) (sx.coeff j)=s.coeff j := by
    rw [rec.reflectS]
    ext; simp only [coeff_reflect,revAt_invol]
  have pairzero : s.coeff j+sx.coeff j=0 := by
    rcases mul_eq_zero.mp z with z|z
    · rw [rec.reflectS,z,zero_add];ext; rw [coeff_reflect,coeff_zero,coeff_zero]
    · rw [←inv,z,add_zero];ext; rw [coeff_reflect,coeff_zero,coeff_zero]
  have ca:=congrArg (fun u : R => u.coeff 0) ((refl j hj).symm.trans pairzero)
  dsimp only at ca
  rw [coeff_add,coeff_X_pow,if_neg (by omega),coeff_interval,if_pos (by omega),
      add_zero,coeff_zero] at ca
  exact one_ne_zero ca

theorem impossible {s t sx tx v vx : Box} {c r : ℕ} (hc : 0<c) (hr : 0<r) :
    ¬ Rectangle c (2*r-1) s t sx tx v vx := by
  intro rec
  rcases (show r=1 ∨ 1<r by omega) with rfl|e
  · exact short_side rec hc
  · exact big_side rec hc e

#print axioms impossible
end
end OddRectangle
