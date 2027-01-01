import Comparison.Unbounded

/-!
Nonnegativity of a quadratic form on a triangular patch. A two-variable
test and one completion of the square suffice. All comparisons are
polynomial, including when a diagonal coefficient vanishes.
-/
namespace Prophet58.Encounter.Wait
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def Side (a b d : ℝ) := 0 ≤ a ∧ 0 ≤ b ∧ (0 ≤ d ∨ d*d ≤ a*b)

def form (a b c d e f x y z : ℝ) :=
  a*x*x+b*y*y+c*z*z+2*(d*x*y+e*x*z+f*y*z)

def hinge (a b c d e f : ℝ) :=
  0 < a ∧ Side (a*b-d*d) (a*c-e*e) (a*f-d*e)

def Triangle (a b c d e f : ℝ) :=
  Side a b d ∧ Side a c e ∧ Side b c f ∧
  ((0 ≤ d ∧ 0 ≤ e) ∨ (0 ≤ d ∧ 0 ≤ f) ∨ (0 ≤ e ∧ 0 ≤ f) ∨
    hinge a b c d e f ∨ hinge b a c d f e ∨ hinge c a b e f d)

variable {a b c d e f x y z : ℝ}

theorem Side.nonneg (q : Side a b d) (u : 0 ≤ x) (v : 0 ≤ y) :
    0 ≤ a*x*x+b*y*y+2*d*x*y := by
  rcases q with ⟨h,k,l|l⟩
  · positivity
  rcases h.eq_or_lt with h|h
  · have m : d = 0 := by nlinarith
    rw [← h,m]
    positivity
  apply nonneg_of_mul_nonneg_right _ h
  have p := mul_nonneg (sub_nonneg.mpr l) (sq_nonneg y)
  linarith only [p,sq_nonneg (a*x+d*y)]

theorem hinge.nonneg (q : hinge a b c d e f) (v : 0 ≤ y) (w : 0 ≤ z) :
    0 ≤ form a b c d e f x y z := by
  apply nonneg_of_mul_nonneg_right _ q.1
  unfold form
  linarith only [q.2.nonneg v w,sq_nonneg (a*x+d*y+e*z)]

theorem Triangle.nonneg (q : Triangle a b c d e f)
    (u : 0 ≤ x) (v : 0 ≤ y) (w : 0 ≤ z) : 0 ≤ form a b c d e f x y z := by
  rcases q with ⟨ab,ac,bc,⟨p,r⟩|⟨p,r⟩|⟨p,r⟩|h|h|h⟩
  · unfold form
    linarith only [bc.nonneg v w,mul_nonneg ab.1 (sq_nonneg x),
      mul_nonneg (mul_nonneg p u) v,mul_nonneg (mul_nonneg r u) w]
  · unfold form
    linarith only [ac.nonneg u w,mul_nonneg ab.2.1 (sq_nonneg y),
      mul_nonneg (mul_nonneg p u) v,mul_nonneg (mul_nonneg r v) w]
  · unfold form
    linarith only [ab.nonneg u v,mul_nonneg ac.2.1 (sq_nonneg z),
      mul_nonneg (mul_nonneg p u) w,mul_nonneg (mul_nonneg r v) w]
  · exact h.nonneg v w
  · rw [show form a b c d e f x y z = form b a c d f e y x z by unfold form;ring]
    exact h.nonneg u w
  rw [show form a b c d e f x y z = form c a b e f d z x y by unfold form;ring]
  exact h.nonneg u v

/-- A polynomial patch in two independent coordinates. The values
along the two coordinate axes are in the quadratic Bernstein basis.
The twist is the coefficient of the mixed term. -/
def patch (a b c d e f t r : ℝ) :=
  a+2*(b-a)*t+(a-2*b+c)*t*t+2*(d-a)*r+(a-2*d+e)*r*r+2*f*t*r

def Square (a b c d e f : ℝ) :=
  Triangle a c e b d (b+d-a+f) ∧
  Triangle (c+e-a+2*f) e c (b+e-a+f) (d+c-a+f) (b+d-a+f)

theorem Square.nonneg (q : Square a b c d e f) (u : 0 ≤ x) (v : x ≤ 1)
    (w : 0 ≤ y) (h : y ≤ 1) : 0 ≤ patch a b c d e f x y := by
  rcases le_total (x+y) 1 with l|l
  · have p := q.1.nonneg (sub_nonneg.mpr l) u w
    unfold form at p
    unfold patch
    linarith only [p]
  have p := q.2.nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr v) (sub_nonneg.mpr h)
  unfold form at p
  unfold patch
  linarith only [p]

#print axioms Square.nonneg
end
end Prophet58.Encounter.Wait
