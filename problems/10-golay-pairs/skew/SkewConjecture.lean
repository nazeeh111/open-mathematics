import SkewOrdinary
import LaurentSplit

/-! Statements from the two ternary rows and every ordinary positive lag.
No assumed decomposition or auxiliary number-theoretic hypothesis. -/
open GolayDivision Finset
namespace GolaySkew
noncomputable section
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem support_estimate {x y u : R} {t : ℤ} {w : ℕ}
    (hu : (y*u) 0=1) (hs : skew t x) (hw : 0<w)
    (h : x*rev x+y*rev y=(w:R)) :
    ∃ m : ℕ, w=m*m ∧ 4*((x.support.card:ℤ)+y.support.card) ≤ 3*(w:ℤ)+2*m := by
  letI : DecompositionMonoid A := decompose
  exact skew_estimate hu hs hw h

theorem centered_factorization {m : ℕ} (hm : 0<m)
    {f g h : R} (hh : (g*h) 0=1) (hs : rev f= -f)
    (gram : f*rev f+g*rev g=(m:R)*(m:R)) :
    ∃ (a b : R) (j : ℤ), a*rev a+b*rev b=(m:R) ∧
      f=b*rev a-a*rev b ∧
      (g=(a*a+b*b)*shift j ∨ g= -((a*a+b*b)*shift j)) := by
  letI : DecompositionMonoid A := decompose
  exact factor_skew hm hh hs gram

/-- The skew-row conjecture. Weight is the sum of the two support sizes. -/
theorem skew_classification {x y : R} {t : ℤ}
    (hx : ternary x) (hy : ternary y) (ho : ordinary x y) (hs : skew t x) :
    (x=0 ∧ y.support.card≤1) ∨
    (x.support.card+y.support.card=4 ∧ twoSites x y) := by
  have gr:=ordinary_gram ho hx hy
  by_cases h : x=0
  · left
    refine ⟨h,?_⟩
    rw [h,zero_mul,zero_add,Finsupp.support_zero,card_empty,zero_add] at gr
    by_cases sz : y.support.card=0
    · omega
    have yy : y*rev y=Finsupp.single 0 (y.support.card:ℤ) := by
      rw [gr,AddMonoidAlgebra.natCast_def]
    obtain ⟨i,c,hc⟩:=divisor_site (by omega) yy
    exact card_le_one.mpr (by
      intro a ha b hb
      rw [hc] at ha hb
      have eq (k : ℤ) (hk : k∈(Finsupp.single i c).support) : k=i := by
        by_contra bad
        exact Finsupp.mem_support_iff.mp hk (Finsupp.single_eq_of_ne (Ne.symm bad))
      exact (eq a ha).trans (eq b hb).symm)
  right
  letI : DecompositionMonoid A := decompose
  have alt := skew_alternative hx hy hs gr
  have small : x.support.card+y.support.card≤4 := by omega
  have form:=two_sites_of_bound hx hy ho hs h small
  refine ⟨?_,form⟩
  obtain ⟨i,j,d,hd,a,b,_,_⟩:=form
  rw [a,b,card_pair (by omega),card_pair (by omega)]

#print axioms support_estimate
#print axioms centered_factorization
#print axioms skew_classification
end
end GolaySkew
