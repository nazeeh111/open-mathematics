import GaussianUnits
import SkewFactor
import SkewCount

/-! From a skew row of square norm to two Gaussian products. -/
open GolayDivision
namespace GolaySkew
noncomputable section
set_option maxHeartbeats 5000000
set_option Elab.async false

def shift (j : ℤ) : R := AddMonoidAlgebra.single j 1

lemma real_shift (j : ℤ) :
    (AddMonoidAlgebra.single j 1 : A) = pair (shift j) 0 := by
  apply Finsupp.ext
  intro i
  change Finsupp.single j (1 : GaussianInt) i =
    ⟨Finsupp.single j (1 : ℤ) i,0⟩
  by_cases h : j=i
  · rw [h,Finsupp.single_eq_same,Finsupp.single_eq_same]; rfl
  · rw [Finsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne h]; rfl

lemma real_nat (m : ℕ) : pair (m:R) 0 = (m:A) := by
  rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.natCast_def]
  apply Finsupp.ext
  intro i
  rw [pair_apply]
  by_cases h : 0=i
  · subst i; rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
    apply Zsqrtd.ext <;> simp
  · rw [Finsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne h]; rfl

lemma pair_negative (a b : R) : -pair a b=pair (-a) (-b) := by
  apply Finsupp.ext; intro i; rfl

lemma product_conj (a b : R) :
    pair a b * conjG (pair a b) = pair (a*a+b*b) 0 := by
  rw [conj_pair,pair_mul,pair_eq]
  constructor <;> ring

lemma product_dual (a b : R) :
    pair a b * mirror (conjG (pair a b)) =
    pair (a*rev a + b*rev b) (b*rev a-a*rev b) := by
  rw [conj_pair,mirror_pair,map_neg,pair_mul,pair_eq]
  constructor <;> ring

lemma lift_real (a b : R) : pair a 0 * pair b 0 = pair (a*b) 0 := by
  rw [pair_mul]; simp

lemma coeff_one {g h : R} (hh : (g*h) 0 = 1) :
    IsUnit ((pair g 0 * pair h 0) 0) := by
  rw [lift_real,pair_apply,hh]
  exact isUnit_one

lemma relatively_prime [DecompositionMonoid A] {m : ℕ} (hm : 0<m)
    {f g h : R} (hh : (g*h) 0=1)
    (e : pair (m:R) f * conjG (pair (m:R) f) = pair g 0 * mirror (pair g 0)) :
    IsRelPrime (pair (m:R) f) (conjG (pair (m:R) f)) := by
  intro x hl hr
  have hd := dvd_add hl hr
  rw [conj_pair,pair_add,add_neg_cancel,←Nat.cast_add,real_nat,
    AddMonoidAlgebra.natCast_def] at hd
  have hn : ((↑(m+m)) : GaussianInt) ≠ 0 := by
    intro h0
    have ht := congrArg Zsqrtd.re h0
    simp at ht
    omega
  have hx : x ∣ pair g 0 * mirror (pair g 0) := by
    rw [←e]; exact dvd_mul_of_dvd_left hl _
  obtain ⟨p,q,hp,hq,hx⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  have hq' : q ∣ pair (rev g) 0 := by simpa only [mirror_pair,map_zero] using hq
  have hrev : (rev g*rev h) 0=1 := by rw [←map_mul,rev_apply,neg_zero,hh]
  rw [hx] at hd ⊢
  exact (unit_of_divides hn ((dvd_mul_right _ _).trans hd)
    (dvd_mul_of_dvd_left hp _) (coeff_one hh)).mul
    (unit_of_divides hn ((dvd_mul_left _ _).trans hd)
      (dvd_mul_of_dvd_left hq' _) (coeff_one hrev))

lemma eval_nat (m : ℕ) : (m:R) 0=(m:ℤ) := by
  rw [AddMonoidAlgebra.natCast_def]
  exact Finsupp.single_eq_same

theorem factor_skew [DecompositionMonoid A] {m : ℕ} (hm : 0<m)
    {f g h : R} (hh : (g*h) 0=1) (skew : rev f= -f)
    (gram : f*rev f+g*rev g=(m:R)*(m:R)) :
    ∃ (a b : R) (j : ℤ), a*rev a+b*rev b=(m:R) ∧
      f=b*rev a-a*rev b ∧
      (g=(a*a+b*b)*shift j ∨ g= -((a*a+b*b)*shift j)) := by
  have norm : pair (m:R) f*conjG (pair (m:R) f)=pair g 0*mirror (pair g 0) := by
    rw [product_conj,mirror_pair,map_zero,lift_real,pair_eq]
    rw [skew,mul_neg] at gram
    constructor
    · rw [←gram]; ring
    · rfl
  have real_g : conjG (pair g 0)=pair g 0 := by simp [conj_pair]
  have dual : mirror (pair (m:R) f)=conjG (pair (m:R) f) := by
    rw [mirror_pair,map_natCast,skew,conj_pair]
  obtain ⟨x,h1,h2⟩ := split_norm conjG mirror conj_conj mirror_mirror
    real_g dual norm (relatively_prime hm hh norm)
  obtain ⟨a,b,rfl⟩:=exists_pair x
  rw [product_conj] at h1
  rw [product_dual] at h2
  have nz : pair g 0 ≠ 0 := by
    intro hz
    have e := coeff_one hh
    rw [hz,zero_mul] at e
    exact e.ne_zero rfl
  have nl : pair (m:R) f ≠ 0 := by
    intro he
    have t:=congrArg (fun y : A => (y 0).re) he
    change (m:R) 0 = (0:ℤ) at t
    rw [eval_nat] at t
    omega
  have not1 := h1.ne_zero_iff.mpr nz
  have not2 := h2.ne_zero_iff.mpr nl
  obtain ⟨j,hj⟩:=real_associated (by simp [conj_pair]) real_g not1 h1
  have hc := dual_associated (by
    rw [conj_pair,mirror_pair,map_add,map_mul,map_mul,map_neg,map_sub,map_mul,map_mul]
    simp only [double_rev,pair_eq]
    constructor <;> ring) (by rw [←dual,mirror_mirror]) not2 h2
  have pos : pair (m:R) f=pair (a*rev a+b*rev b) (b*rev a-a*rev b) := by
    rcases hc with h|h
    · exact h
    rw [pair_negative,pair_eq] at h
    have t:=congrArg (fun y : R => y 0) h.1
    change (m:R) 0 = -(energy a+energy b) at t
    rw [eval_nat] at t
    have ea:=card_energy a
    have eb:=card_energy b
    omega
  rw [pair_eq] at pos
  refine ⟨a,b,j,pos.1.symm,pos.2,?_⟩
  rw [real_shift,lift_real,pair_negative] at hj
  exact hj.imp (fun h => (pair_eq.mp h).1) (fun h => (pair_eq.mp h).1)

#print axioms factor_skew
end
end GolaySkew
