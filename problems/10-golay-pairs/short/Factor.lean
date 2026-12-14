import Coincide
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! Integral quotient, its norm and its energy-one specialization. -/
namespace GolayShort
open GolayDivision Finset
open scoped Pointwise
set_option maxHeartbeats 3500000
set_option Elab.async false
noncomputable section


variable {f : Frame} {a b u v c e : R}

lemma twice_equal (ta : ternary a) (tb : ternary b)
    (s : a.support=b.support) : (2:R) ∣ a-b := by
  rw [twice]
  intro i
  have x:=ta i
  have y:=tb i
  have eq : i∈a.support ↔ i∈b.support := by rw [s]
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff] at eq
  change (2:ℤ) ∣ a i-b i
  omega

lemma twice_dot (d : (2:R) ∣ a-b) (g : (2:R) ∣ u-v) :
    (2:R) ∣ rev a*u+rev b*v := by
  have r : (2:R) ∣ rev a-rev b := by
    have t:=map_dvd rev d
    simpa only [map_sub,map_ofNat] using t
  rw [show rev a*u+rev b*v=(rev a-rev b)*u+rev b*(u-v)+2*(rev b*v) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left r _) (dvd_mul_of_dvd_right g _))
    (dvd_mul_right _ _)

lemma twice_det (d : (2:R) ∣ a-b) (g : (2:R) ∣ u-v) :
    (2:R) ∣ a*v-b*u := by
  rw [show a*v-b*u=(a-b)*v-b*(u-v) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left d _) (dvd_mul_of_dvd_right g _)

lemma both_dvd {d : ℕ} (odd : d%2=1)
    (h : (d:R) ∣ a) (k : (2:R) ∣ a) : ((2*d:ℕ):R) ∣ a := by
  rw [dvd_iff] at h ⊢
  rw [twice] at k
  intro i
  obtain ⟨w,hw⟩:=h i
  have y:=Int.emod_eq_zero_of_dvd (k i)
  rw [hw, Int.mul_emod,show (d:ℤ)%2=1 by omega,one_mul,Int.emod_emod] at y
  obtain ⟨r,hr⟩:=Int.dvd_of_emod_eq_zero y
  refine ⟨r,?_⟩
  rw [hw,hr,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma divide_short (h : good f a b) (m : mass a b=2*f.d)
    (k : good f u v) (tu : ternary u) (tv : ternary v)
    (s : u.support=v.support) :
    ∃ c e, u=model a b c e ∧ v=mate a b c e := by
  obtain ⟨ta,tb⟩:=minimal_ternary h m
  have d:=twice_equal ta tb (support_equal h m)
  have g:=twice_equal tu tv s
  obtain ⟨c,hc⟩:=both_dvd f.odd (gram_dvd h k) (twice_dot d g)
  obtain ⟨e,he⟩:=both_dvd f.odd (cross_dvd h k) (twice_det d g)
  have pos : 0<2*f.d := by have:=f.hd;omega
  refine ⟨c,e,scalar_cancel pos ?_,scalar_cancel pos ?_⟩
  · unfold model
    rw [mul_sub,mul_left_comm _ a,mul_left_comm _ (rev b),←hc,←he,←minimal_norm h m]
    unfold gram;ring
  · unfold mate
    rw [mul_add,mul_left_comm _ b,mul_left_comm _ (rev a),←hc,←he,←minimal_norm h m]
    unfold gram;ring

lemma Frame.original (f : Frame) : good f f.X f.Y := by
  unfold good;rw [mul_comm,sub_self];exact dvd_zero _

lemma Frame.shorter (f : Frame) : 0<2*f.d := by have:=f.hd;omega

theorem quotient (h : good f a b) (m : mass a b=2*f.d) :
    ∃ c e, f.X=model a b c e ∧ f.Y=mate a b c e ∧
      gram c e=((f.n/f.d:ℕ):R) ∧ ternary c ∧ ternary e ∧
      sites f.n=(a.support+c.support)∪((rev b).support+e.support) ∧
      exactSum a.support c.support (rev b).support e.support := by
  obtain ⟨ta,tb⟩:=minimal_ternary h m
  have s:=support_equal h m
  obtain ⟨tx,sx⟩:=binary_word f.bx
  obtain ⟨ty,sy⟩:=binary_word f.byn
  obtain ⟨c,e,hc,he⟩:=divide_short h m f.original tx ty (sx.trans sy.symm)
  have n:=minimal_norm h m
  obtain ⟨tc,te,ws,ds,_⟩:=packed f.shorter ta tb s n tx ty (sx.trans sy.symm) hc he
  rw [sx] at ws
  refine ⟨c,e,hc,he,?_,tc,te,ws,ds⟩
  have t : gram (model a b c e) (mate a b c e)=gram a b*gram c e :=
    normProduct a b c e
  rw [←hc,←he,n,f.norm] at t
  apply scalar_cancel f.shorter
  rw [←t,←Nat.cast_mul,mul_assoc,Nat.mul_div_cancel' f.factor]

theorem factor_iff (f : Frame) (a b : R) :
    (good f a b ∧ mass a b=2*f.d) ↔
    (gram a b=((2*f.d:ℕ):R) ∧
      ∃ c e, f.X=model a b c e ∧ f.Y=mate a b c e) := by
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨c,e,hc,he,_⟩:=quotient h m
    exact ⟨minimal_norm h m,c,e,hc,he⟩
  · rintro ⟨g,c,e,hc,he⟩
    constructor
    · unfold good
      rw [hc,he,show model a b c e*b-mate a b c e*a= -(gram a b*e) by
        unfold gram model mate;ring,g,Nat.cast_mul,Nat.cast_ofNat]
      exact ⟨-(2*e),by ring⟩
    · rw [←gram_zero,g,AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_apply,
         if_pos rfl,Nat.cast_mul,Nat.cast_ofNat]

#print axioms quotient
#print axioms factor_iff
end
end GolayShort
