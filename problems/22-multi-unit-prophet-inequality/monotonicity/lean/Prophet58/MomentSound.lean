import Prophet58.MomentFormula
import Prophet58.MomentPoly
import Prophet58.MomentInverse

/-! Soundness of the two continued fractions and the scalar
comparison on a region of the (d,e) square. -/
namespace Prophet58.Moment
noncomputable section

def margin (d e : ℝ) :=
  let r := rho d (tiltL d e)
  let w := rho (d+e) (tiltR d e)
  let v := 1+d*w
  ∃ L : Chain d (d+e) r 1 (1-e*r), ∃ R : Chain e (e+d) w v (v-d*w),
     399/1000*(1/L.t0+v/R.t0) < horner (-(number d e)) 1 11

namespace Jet
variable {a b c D E R V B T : Jet} {p : Square} {x y z d e h r v t : ℝ}

theorem Fits.horner_eval (f : Fits p a x) (j n : ℕ) (hj : 0 < j) :
    Fits p (horner a j n) (Moment.horner x j n) := by
  induction n generalizing j with
  | zero => simpa [horner,Moment.horner] using base p 1
  | succ n ih =>
    rw [horner,Moment.horner]
    simpa only [Nat.cast_one] using (base p 1).add
      ((f.mul (constant p 1 j hj)).mul (ih (j+1) (by omega)))

theorem Fits.rho_eval (l : Fits p D d) (f : Fits p a x) :
    Fits p (rho D a) (Moment.rho d x) :=
  f.mul ((l.mul f).horner_eval 2 6 (by decide))

theorem Fits.step_eval (l : Fits p D d) (u : Fits p a h)
    (fr : Fits p R r) (fv : Fits p V v) (fb : Fits p B x)
    (ft : Fits p T t) (qt : T.passes = true) (j : ℕ) :
    Fits p (step D a R V B j T) (link d h r v x j t) := by
  have f := base p (j+1)
  have o := base p 1
  rw [Nat.cast_succ] at f
  rw [Nat.cast_one] at o
  have z1 := (fr.add ((f.mul l).mul fb)).add (((base p j).mul u).mul fv)
  have z2 := (((f.mul (o.sub ((f.mul l).mul u))).mul fb).mul fv).mul (ft.inverse qt)
  rw [link,diag,div_eq_mul_inv]
  exact z1.add z2

theorem valid_chain (f : Fits p a d) (g : Fits p b e)
    (fr : Fits p R r) (fv : Fits p V v) (ht : (terms a b R V).valid = true) :
    ∃ L : Chain d (d+e) r v (v-e*r), Fits p (terms a b R V).t0 L.t0 := by
  have u := f.add g
  have fb := fv.sub (g.mul fr)
  simp only [Terms.valid,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨h3,h2⟩,h1⟩,h0⟩ := ht
  have q : Fits p (whole 2) 2 := by simpa using base p 2
  have v3 := f.step_eval u fr fv fb q (by decide) 3
  have v2 := f.step_eval u fr fv fb v3 h3 2
  have v1 := f.step_eval u fr fv fb v2 h2 1
  have v0 := f.step_eval u fr fv fb v1 h1 0
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at v3 v2 v1 v0
  refine ⟨⟨_,_,_,_,v0.positive h0,v1.positive h1,v2.positive h2,v3.positive h3,
    rfl,rfl,rfl,rfl⟩,v0⟩

theorem Fits.left_eval (l : Fits p a d) (u : Fits p b e) :
    Fits p (tiltL a b) (Moment.tiltL d e) := by
  have q := (constant p 27 10 (by decide)).add
    (((constant p 1 2 (by decide)).mul u).sub ((constant p 3 10 (by decide)).mul l))
  push_cast at q
  exact q

theorem Fits.right_eval (l : Fits p a d) (u : Fits p b e) :
    Fits p (tiltR a b) (Moment.tiltR d e) := by
  have q := ((constant p 27 10 (by decide)).sub (u.mul u)).sub
    ((constant p 65 100 (by decide)).mul l)
  push_cast at q
  exact q

theorem Fits.target_eval (l : Fits p a d) (u : Fits p b e) :
    Fits p (target a b) (Moment.target d e) := by
  have q := (constant p 15265 100000 (by decide)).add
    (((((constant p 1175 10000 (by decide)).mul u).sub
      ((constant p 15 1000 (by decide)).mul (u.mul u))).sub
      ((constant p 1 10 (by decide)).mul (l.mul u))).sub
      ((constant p 103 1000 (by decide)).mul (l.mul l)))
  push_cast at q
  exact q

theorem Fits.cube_eval (l : Fits p a d) : Fits p (cube a) (Moment.cube d) :=
  l.mul (l.mul l)

theorem Fits.correction_eval (l : Fits p a d) (u : Fits p b e) :
    Fits p (correction a b) (Moment.correction d e) := by
  have q := (((l.mul (l.add u)).add (u.mul u)).mul (constant p 1 12 (by decide))).sub
    ((((l.add u).cube_eval).mul (l.cube_eval.add u.cube_eval)).mul
      (constant p 1 120 (by decide)))
  push_cast at q
  exact q

theorem Fits.number_eval (l : Fits p a d) (u : Fits p b e) :
    Fits p (number a b) (Moment.number d e) := by
  have a0 := l.correction_eval u
  have h := constant p 1 2 (by decide)
  have q := (h.sub ((base p 2).mul a0)).add
    ((((l.left_eval u).add (l.right_eval u)).sub (u.mul (h.sub a0))).mul (l.target_eval u))
  push_cast at q
  exact q

set_option maxHeartbeats 1500000 in
theorem sound (l : Fits p a d) (u : Fits p b e) (test : score a b = true) :
    margin d e := by
  have o : Fits p (whole 1) 1 := by simpa using base p 1
  have z : Fits p (whole 0) 0 := by simpa using base p 0
  have r0 := l.rho_eval (l.left_eval u)
  have w := (l.add u).rho_eval (l.right_eval u)
  have v0 := o.add (l.mul w)
  simp only [score, Bool.and_eq_true] at test
  obtain ⟨⟨f,g⟩,t⟩ := test
  obtain ⟨L,hL⟩ := valid_chain l u r0 o f
  obtain ⟨R,hR⟩ := valid_chain u l w v0 g
  have s := (z.sub (l.number_eval u)).horner_eval 1 11 (by decide)
  have fac : Fits p (coeff 399 1000) (399/1000) := by
    simpa using constant p 399 1000 (by decide)
  have rL := hL.inverse (by simp only [Terms.valid,Bool.and_eq_true] at f;exact f.2)
  have rR := hR.inverse (by simp only [Terms.valid,Bool.and_eq_true] at g;exact g.2)
  have a1 := (s.sub (fac.mul (rL.add (v0.mul rR)))).positive t
  refine ⟨L,R,?_⟩
  rw [zero_sub] at a1
  rw [one_div, div_eq_mul_inv (1+d*_)]
  exact sub_pos.mp a1

end Jet
end
end Prophet58.Moment
