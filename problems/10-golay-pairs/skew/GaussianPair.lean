import LaurentEnds
import LaurentDiv
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! A coordinate model of Gaussian Laurent polynomials. -/
open GolayDivision Finset
namespace GolaySkew
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false

abbrev A := Lr GaussianInt
def pair (a b : R) : A := Finsupp.zipWith (fun x y => (⟨x,y⟩ : GaussianInt)) rfl a b
@[simp] lemma pair_apply (a b : R) (i : ℤ) :
    pair a b i=⟨a i,b i⟩ := rfl

lemma pair_eq {a b c d : R} : pair a b=pair c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have u (i : ℤ) := congrArg (fun z : A => z i) h
    exact ⟨Finsupp.ext (fun i => congrArg Zsqrtd.re (u i)),
      Finsupp.ext (fun i => congrArg Zsqrtd.im (u i))⟩
  · rintro ⟨rfl,rfl⟩; rfl

lemma exists_pair (h : A) : ∃ a b, h=pair a b := by
  refine ⟨Finsupp.mapRange Zsqrtd.re (by rfl) h,
    Finsupp.mapRange Zsqrtd.im (by rfl) h,?_⟩
  apply Finsupp.ext
  intro i
  rfl

private lemma coeff_on {K : Type*} [CommRing K] (f g : Lr K) (i : ℤ)
    (s : Finset ℤ) (hs : f.support ⊆ s) :
    (f*g) i = ∑ j ∈ s, f j * g (i-j) := by
  rw [left_coeff,Finsupp.sum]
  exact sum_subset hs (fun j _ hj => by simp [show f j=0 by simpa using hj])

lemma pair_mul (a b c d : R) :
    pair a b * pair c d=pair (a*c-b*d) (a*d+b*c) := by
  let s := a.support ∪ b.support
  have ha : a.support ⊆ s := subset_union_left
  have hb : b.support ⊆ s := subset_union_right
  have hs : (pair a b).support ⊆ s := by
    intro i hi
    by_contra bad
    have hz : a i=0 ∧ b i=0 := by simpa [s] using bad
    exact Finsupp.mem_support_iff.mp hi (by rw [pair_apply,hz.1,hz.2]; rfl)
  let rea : GaussianInt →+ ℤ :=
    ⟨⟨Zsqrtd.re,rfl⟩,fun _ _ => rfl⟩
  let ima : GaussianInt →+ ℤ :=
    ⟨⟨Zsqrtd.im,rfl⟩,fun _ _ => rfl⟩
  apply Finsupp.ext
  intro i
  rw [coeff_on _ _ _ s hs,pair_apply,Finsupp.sub_apply,Finsupp.add_apply,
    coeff_on _ _ _ s ha,coeff_on _ _ _ s hb,coeff_on _ _ _ s ha,coeff_on _ _ _ s hb]
  apply Zsqrtd.ext
  · change rea _ = _
    rw [map_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    change a j*c (i-j)+(-1)*b j*d (i-j) = _
    ring
  · change ima _ = _
    rw [map_sum,←sum_add_distrib]
    rfl

lemma pair_add (a b c d : R) : pair a b+pair c d=pair (a+c) (b+d) := by
  ext i <;> rfl

private def starCoeffs (x : A) : A := Finsupp.mapRange star (star_zero _) x
private lemma starPair (a b : R) : starCoeffs (pair a b)=pair a (-b) := by
  apply Finsupp.ext; intro i; rfl

def conjG : A →+* A where
  toFun := starCoeffs
  map_zero' := by apply Finsupp.ext; intro i; rfl
  map_one' := by
    change Finsupp.mapRange star _ (Finsupp.single 0 1 : A) = _
    rw [Finsupp.mapRange_single,star_one]; rfl
  map_add' x y := by
    apply Finsupp.ext
    intro i
    exact star_add (x i) (y i)
  map_mul' x y := by
    obtain ⟨a,b,rfl⟩:=exists_pair x
    obtain ⟨c,d,rfl⟩:=exists_pair y
    rw [pair_mul,starPair,starPair,starPair,pair_mul]
    simp [neg_add,add_comm]

lemma conj_pair (a b : R) : conjG (pair a b)=pair a (-b) := starPair a b
@[simp] lemma conj_apply (x : A) (i : ℤ) : conjG x i=star (x i) := rfl
@[simp] lemma conj_conj (x : A) : conjG (conjG x)=x := by
  apply Finsupp.ext
  intro i; simp

def mirror : A →+* A := AddMonoidAlgebra.mapDomainRingHom GaussianInt (-AddMonoidHom.id ℤ)
@[simp] lemma mirror_apply (a : A) (i : ℤ) : mirror a i=a (-i) := by
  have h := Finsupp.mapDomain_apply (f := fun j : ℤ => -j) neg_injective a (-i)
  simpa [mirror, AddMonoidAlgebra.mapDomainRingHom] using h

@[simp] lemma mirror_mirror (a : A) : mirror (mirror a)=a := by
  apply Finsupp.ext; intro i; simp

lemma mirror_pair (a b : R) : mirror (pair a b)=pair (rev a) (rev b) := by
  apply Finsupp.ext; intro i; simp

#print axioms pair_mul
#print axioms mirror_pair
end
end GolaySkew
