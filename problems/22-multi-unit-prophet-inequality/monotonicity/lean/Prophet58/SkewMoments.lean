import Prophet58.SkewCharge
import Prophet58.HeatMeans
import Mathlib.Tactic.LinearCombination

/-! Conditional moments. The changes of variance in the two children
need not agree. In particular their skew contributions couple to the
conditional spatial changes. -/
namespace Prophet58.Skew
noncomputable section
open Heat

def sCoef (p c g : ℝ) := 2*p-1-3*c*(1-g)
def tCoef (p c g : ℝ) := g*(2*p+2*c-1-3*c*(1-g))
def jCoef (p c g : ℝ) :=
  p^2-g*(1-3*p*(1-p))-3*c*(1-g)*(1+(1-2*p)*g)

def rem4 (d l : ℝ) := 22/100*d^4/24+43/100*l*d^2/4+22/100*(3/5)*l^2/4

def remBound (p c g : ℝ) :=
  22/100/24*p*(1-3*p*(1-p))+
  43/100/4*c*p*yCoef p g+
  22/100*(3/5)/4*c^2*zCoef p g

theorem rem_mean (p c g u : ℝ) :
    mix p (rem4 (ds p u) (ls p g c u)) (rem4 (dr p u) (lr p g c u)) =
      (1-p)*u^4*remBound p c g := by
  unfold remBound yCoef zCoef mix rem4 ds dr ls lr
  ring

def mixed (p c g u A B C : ℝ) :=
  c*p*u*(1-g)*A+c*u^2*(p*yCoef p g-c*zCoef p g)*B/2+
  c*p*u^3*jCoef p c g*C/6

set_option maxHeartbeats 1000000 in
theorem mixed_mean (p c g u A B C : ℝ) :
    mix p (ls p g c u * main A B C (ds p u) (ls p g c u))
      (lr p g c u * main A B C (dr p u) (lr p g c u)) =
      (1-p)*u^2*mixed p c g u A B C := by
  unfold mix main ds dr ls lr mixed yCoef zCoef jCoef
  ring

def account (r b z P A B C D E d l : ℝ) :=
  main (P+b*C) (A+b*D) (B+b*E) d l - z*l*(B+main C D E d l) + rem4 d l/r^3

def mean (p c g u r b z A B C D E : ℝ) :=
  (p-c)*(A+b*D)/2 + p*u*sCoef p c g*(B+b*E)/6 -
   z*(c*B+mixed p c g u C D E) + u^2*remBound p c g/r^3

theorem account_mean (p c g u r b z P A B C D E : ℝ) :
    mix p (account r b z P A B C D E (ds p u) (ls p g c u))
      (account r b z P A B C D E (dr p u) (lr p g c u)) =
      (1-p)*u^2*mean p c g u r b z A B C D E := by
  have h := cubic p g c u (P+b*C) (A+b*D) (B+b*E)
  have m := mixed_mean p c g u C D E
  have n := average p g c u
  have t := rem_mean p c g u
  unfold mix at h m n t
  unfold mix account mean sCoef
  simp only [div_eq_mul_inv]
  linear_combination h-z*m-z*B*n+(r^3)⁻¹*t

end
end Prophet58.Skew
