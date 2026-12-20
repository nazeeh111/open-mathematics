import CrossingSums
import Mathlib.Tactic.Ring

/-! Counts at a crossing with idle participants. The entries at each
end count filters with a specified intersection with the idle set.
The inequalities do not require that the entries be realizable. -/
namespace IrvingLeather.Separator
open Finset IrvingLeather.Crossing
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]

theorem all_sets {f : X → E} (hf : Function.Surjective f) (F : Finset X → ℚ) :
    ∑ S : Finset E, F (lines f S)^2 ≤ ∑ T : Finset X, F T ^ 2 := by
  rw [← sum_image (f := fun T => F T ^ 2) (lines_injective hf).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => sq_nonneg (F t))

theorem crossing {f : X → E} {g : Y → E} (hf : Function.Surjective f)
    (hg : Function.Surjective g) (F : Finset X → ℚ) (G : Finset Y → ℚ)
    {c : ℚ} (hF : ∑ S : Finset X, F S ^ 2 ≤ c) (hG : ∑ S : Finset Y, G S ^ 2 ≤ c) :
    ∑ S : Finset E, F (lines f S) * G (lines g S) ≤ c := by
  have h : 2 * (∑ S : Finset E, F (lines f S) * G (lines g S)) ≤
      (∑ S : Finset E, F (lines f S) ^ 2) + (∑ S : Finset E, G (lines g S) ^ 2) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun S _ => by
      linarith only [sq_nonneg (F (lines f S) - G (lines g S))]
  linarith only [h, (all_sets hf F).trans hF, (all_sets hg G).trans hG]

def one (a b x y : ℚ) := a*(x+y) + b*x

theorem one_free (a b x y : ℚ) :
    one a b x y ^ 2 + (a*x)^2 =
      (a*(x+y))^2 + ((a+b)*x)^2 + 2*(a*b)*(x*y) := by
  unfold one
  ring

def two (a b c d x y z w : ℚ) :=
  a*(x+y+z+w) + b*(x+z) + c*(x+y) + d*x

def oriented (a b c d x y z w : ℚ) :=
  (a*(x+y+z+w))^2 + ((a+b)*(x+z))^2 + ((a+c)*(x+y))^2 + ((a+b+c+d)*x)^2

def corrections (a b c d x y z w : ℚ) :=
  2 * (a*b*((x+z)*(y+w)) + (a+c)*(b+d)*(x*y) +
    a*c*((x+y)*(z+w)) + (a+b)*(c+d)*(x*z) + a*d*(x*w) + b*c*(y*z))

/-- The correction counts the two single conflicts and both ways of
distributing the two simultaneous conflicts. Three nonnegative squares
measure the overcount exactly. -/
theorem identity (a b c d x y z w : ℚ) :
    two a b c d x y z w ^ 2 + (a*x)^2 + one a b x y ^ 2 + one a c x z ^ 2 =
      oriented a b c d x y z w + corrections a b c d x y z w := by
  unfold two one oriented corrections
  ring

theorem two_free (a b c d x y z w : ℚ) :
    two a b c d x y z w ^ 2 ≤ oriented a b c d x y z w + corrections a b c d x y z w := by
  rw [← identity]
  exact le_trans (le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _))) (le_add_of_nonneg_right (sq_nonneg _))

/-- A common terminal swap is considered on both sides. The variables
u and v count filters containing the swap at the respective ends. -/
theorem common (a u x v : ℚ) :
    (a*v+x*u)^2 + 6*(a*x)^2 =
      oriented a 0 0 u x 0 0 v + 2*(a*(u-a))*(x*(v-x)) := by
  unfold oriented
  ring

#print axioms crossing
#print axioms one_free
#print axioms identity
#print axioms two_free
#print axioms common
end
end IrvingLeather.Separator
