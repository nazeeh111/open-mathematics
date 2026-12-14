import GaussianDescent

/-! Doubling exponents allows integral centres even when the original
reflection interchanges the two middle sites. -/
open GolayDivision Finset
namespace GolaySkew
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false

def skew (t : ℤ) (x : R) : Prop := ∀ j, x j= -x (t-j)

def atOne : R →+* ℤ := AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ)
  (1 : Multiplicative ℤ →* ℤ) (fun _ _ => Commute.all _ _)

lemma eval_single (i b : ℤ) : atOne (AddMonoidAlgebra.single i b : R) = b := by
  change AddMonoidAlgebra.liftNC (RingHom.id ℤ : ℤ →+ ℤ)
    (1 : Multiplicative ℤ →* ℤ) (AddMonoidAlgebra.single i b : R)=b
  rw [AddMonoidAlgebra.liftNC_single]
  exact mul_one b

lemma rev_single (i b : ℤ) : rev (AddMonoidAlgebra.single i b : R)=
    (AddMonoidAlgebra.single (-i) b : R) := Finsupp.mapDomain_single

lemma at_rev (x : R) : atOne (rev x)=atOne x := by
  have h : atOne.comp rev=atOne := by
    apply AddMonoidAlgebra.ringHom_ext <;> intro i <;>
      rw [RingHom.comp_apply,rev_single,eval_single,eval_single]
  exact DFunLike.congr_fun h x

lemma weight_square {x y : R} {w : ℕ} (sk : rev x= -x)
    (h : x*rev x+y*rev y=(w:R)) : w=(atOne y).natAbs*(atOne y).natAbs := by
  have z:=congrArg atOne sk
  rw [map_neg,at_rev] at z
  have u:=congrArg atOne h
  rw [map_add,map_mul,map_mul,at_rev,at_rev,map_natCast,
    show atOne x=0 by omega,zero_mul,zero_add] at u
  have p:=congrArg Int.natAbs u
  simpa [Int.natAbs_mul] using p.symm

def twice : ℤ →+ ℤ where
  toFun j := 2*j
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

def dilate : R →+* R := AddMonoidAlgebra.mapDomainRingHom ℤ twice

lemma two_inj : Function.Injective twice := by
  intro i j h
  change 2*i=2*j at h
  omega

lemma dilate_even (x : R) (j : ℤ) : dilate x (2*j) = x j :=
  Finsupp.mapDomain_apply two_inj x j

lemma dilate_odd (x : R) (j : ℤ) (h : ¬∃ i, 2*i=j) : dilate x j = 0 :=
  Finsupp.mapDomain_notin_range (f:=twice) x j h

lemma dilate_card (x : R) : (dilate x).support.card=x.support.card := by
  change (Finsupp.mapDomain twice x).support.card=_
  rw [Finsupp.mapDomain_support_of_injective two_inj,card_image_of_injective _ two_inj]

lemma dilate_rev (x : R) : rev (dilate x)=dilate (rev x) := by
  ext j
  rw [rev_apply]
  by_cases h : ∃ k, 2*k=j
  · obtain ⟨k,rfl⟩:=h
    rw [←mul_neg,dilate_even,dilate_even,rev_apply]
  · rw [dilate_odd _ _ h,dilate_odd]
    rintro ⟨k,hk⟩; exact h ⟨-k,by omega⟩

lemma shift_apply (x : R) (j i : ℤ) : (x*shift j) i=x (i-j) := by
  rw [shift,AddMonoidAlgebra.mul_single_apply]
  simp [sub_eq_add_neg]

lemma shift_card (x : R) (j : ℤ) : (x*shift j).support.card=x.support.card := by
  have h : (x*shift j).support = x.support.image (fun i => i+j) := by
    ext i
    rw [Finsupp.mem_support_iff,shift_apply,←Finsupp.mem_support_iff,mem_image]
    exact ⟨fun h => ⟨i-j,h,by omega⟩,by rintro ⟨a,ha,rfl⟩; simpa using ha⟩
  rw [h,card_image_of_injective _ (fun _ _ u => add_right_cancel u)]

lemma norm_shift (x : R) (t : ℤ) :
    (x*shift t)*rev (x*shift t) = x*rev x := by
  rw [map_mul,mul_mul_mul_comm]
  have u : shift t*rev (shift t)=1 := by
    rw [shift,rev_single,AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul]
    rfl
  rw [u,mul_one]

def center (t : ℤ) (x : R) : R := dilate x * shift (-t)

lemma center_skew {t : ℤ} {x : R} (h : skew t x) :
    rev (center t x)= -center t x := by
  ext j
  rw [rev_apply,center,shift_apply,Finsupp.neg_apply,shift_apply]
  by_cases he : ∃ k, 2*k=j- -t
  · obtain ⟨k,hk⟩:=he
    rw [←hk,show -j- -t=2*(t-k) by omega,dilate_even,dilate_even,h (t-k)]
    congr 2
    omega
  · rw [dilate_odd _ _ he,dilate_odd,neg_zero]
    rintro ⟨k,hk⟩; exact he ⟨t-k,by omega⟩

lemma center_norm {t : ℤ} {x y : R} {w : ℕ} (h : x*rev x+y*rev y=(w:R)) :
    center t x*rev (center t x)+dilate y*rev (dilate y)=(w:R) := by
  rw [center,norm_shift,dilate_rev,dilate_rev,←map_mul,←map_mul,←map_add,h,map_natCast]

#print axioms center_skew
#print axioms weight_square
end
end GolaySkew
