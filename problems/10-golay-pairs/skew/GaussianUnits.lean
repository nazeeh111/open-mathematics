import GaussianPair
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.Group.Int.Units

/-! Unit factors for real and Hermitian Gaussian Laurent polynomials. -/
open GolayDivision
namespace GolaySkew
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false

lemma real_unit {x : A} (hx : IsUnit x) {i : ℤ} {c : GaussianInt}
    (eq : x=Finsupp.single i c) (hc : star c = c) : c=1 ∨ c= -1 := by
  have hz : c.im=0 := by
    have p := congrArg Zsqrtd.im hc
    rw [Zsqrtd.star_im] at p
    omega
  obtain ⟨y,hy⟩:=hx.exists_right_inv
  have u:=congrArg (fun z : A => (z 0).re) hy
  change ((x*y) 0).re= (Finsupp.single (0:ℤ) (1:GaussianInt) 0).re at u
  rw [Finsupp.single_eq_same] at u
  rw [eq,AddMonoidAlgebra.single_mul_apply,Zsqrtd.mul_re,hz] at u
  have us:=isUnit_of_mul_eq_one c.re (y (-i)).re (by simpa using u)
  rcases Int.isUnit_iff.mp us with h|h
  · left; exact Zsqrtd.ext h hz
  · right; apply Zsqrtd.ext <;> simp [h,hz]

lemma assoc_fixed {x y : A} (s : A →+* A) (hx : s x=x) (hy : s y=y)
    (ne : x≠0) (assoc : Associated x y) :
    ∃ u : A, IsUnit u ∧ s u=u ∧ x*u=y := by
  obtain ⟨u,hu⟩:=assoc
  refine ⟨u,u.isUnit,mul_left_cancel₀ ne ?_,hu⟩
  have v:=congrArg s hu
  rwa [map_mul,hx,hy,←hu] at v

lemma dual_associated {x y : A} (hx : mirror (conjG x)=x)
    (hy : mirror (conjG y)=y) (ne : x≠0) (assoc : Associated x y) :
    y=x ∨ y= -x := by
  obtain ⟨u,un,fs,h⟩:=assoc_fixed (mirror.comp conjG) hx hy ne assoc
  obtain ⟨j,c,eq,nc⟩:=unit_site un
  have r:=congrArg (fun z : A => z j) fs
  change mirror (conjG u) j = u j at r
  rw [eq,mirror_apply,conj_apply,Finsupp.single_eq_same] at r
  have hj : j=0 := by
    by_contra bad
    rw [Finsupp.single_eq_of_ne (show j≠ -j by omega),star_zero] at r
    exact nc r.symm
  subst j
  simp only [neg_zero,Finsupp.single_eq_same] at r
  rw [←h,eq]
  rcases real_unit un eq r with hc|hc
  · left; rw [hc]; exact mul_one x
  · right
    rw [hc,Finsupp.single_neg]
    exact mul_neg_one x

lemma real_associated {x y : A} (hx : conjG x=x) (hy : conjG y=y)
    (ne : x≠0) (assoc : Associated x y) :
    ∃ j : ℤ, y=x*(AddMonoidAlgebra.single j 1 : A) ∨ y= -(x*(AddMonoidAlgebra.single j 1 : A)) := by
  obtain ⟨u,un,fs,h⟩:=assoc_fixed conjG hx hy ne assoc
  obtain ⟨j,c,eq,_⟩:=unit_site un
  have r:=congrArg (fun z : A => z j) fs
  change conjG u j = u j at r
  rw [eq,conj_apply,Finsupp.single_eq_same] at r
  refine ⟨j,?_⟩
  change y = x * (AddMonoidAlgebra.single j 1 : A) ∨ y = -(x * (AddMonoidAlgebra.single j 1 : A))
  rw [←h,eq]
  rcases real_unit un eq r with hc|hc
  · left; rw [hc]
  · right; rw [hc,Finsupp.single_neg]; exact mul_neg x (AddMonoidAlgebra.single j 1 : A)

#print axioms real_associated
#print axioms dual_associated
end
end GolaySkew
