import Std

namespace RegularSupport

inductive Vertex where
  | a0 | a1 | a2 | b0 | b1 | b2
  deriving DecidableEq

open Vertex

def point : Vertex → Int × Int
  | a0 => (0, 0)
  | a1 => (6, 0)
  | a2 => (0, 6)
  | b0 => (1, 1)
  | b1 => (4, 1)
  | b2 => (1, 4)

structure Affine where
  slopeX : Int
  slopeY : Int
  intercept : Int

def Affine.value (plane : Affine) (v : Vertex) : Int :=
  plane.slopeX * (point v).1 + plane.slopeY * (point v).2 + plane.intercept

/-- The affine plane touches both endpoints and is strictly below every other
lifted point. -/
def Exposes (height : Vertex → Int) (p q : Vertex) (plane : Affine) : Prop :=
  plane.value p = height p ∧ plane.value q = height q ∧
    ∀ v, v ≠ p → v ≠ q → plane.value v < height v

private theorem weighted_values (plane : Affine) (p q r s : Vertex)
    (sameX : (point p).1 + (point q).1 + (point q).1 =
      (point r).1 + (point s).1 + (point s).1)
    (sameY : (point p).2 + (point q).2 + (point q).2 =
      (point r).2 + (point s).2 + (point s).2) :
    plane.value p + 2 * plane.value q = plane.value r + 2 * plane.value s := by
  have x := congrArg (plane.slopeX * ·) sameX
  have y := congrArg (plane.slopeY * ·) sameY
  simp only [Int.mul_add] at x y
  unfold Affine.value
  omega

private theorem diagonal_height_lt (height : Vertex → Int) (p q r s : Vertex)
    (plane : Affine) (supports : Exposes height p q plane)
    (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (sameX : (point p).1 + (point q).1 + (point q).1 =
      (point r).1 + (point s).1 + (point s).1)
    (sameY : (point p).2 + (point q).2 + (point q).2 =
      (point r).2 + (point s).2 + (point s).2) :
    height p + 2 * height q < height r + 2 * height s := by
  obtain ⟨atP, atQ, below⟩ := supports
  have atCrossing := weighted_values plane p q r s sameX sameY
  have belowR := below r rp rq
  have belowS := below s sp sq
  omega

/-- No integer lift of the six points can strictly expose all three requested
diagonals by lower supporting affine planes. Each diagonal shares a weighted
base point, with coefficients 1/3 and 2/3, with the opposite diagonal of its
trapezoid. The resulting three strict height inequalities sum to a contradiction. -/
theorem no_simultaneous_exposure (height : Vertex → Int) (p01 p12 p20 : Affine) :
    ¬ (Exposes height a0 b1 p01 ∧ Exposes height a1 b2 p12 ∧
      Exposes height a2 b0 p20) := by
  rintro ⟨h01, h12, h20⟩
  have d01 := diagonal_height_lt height a0 b1 a1 b0 p01 h01
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d12 := diagonal_height_lt height a1 b2 a2 b1 p12 h12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d20 := diagonal_height_lt height a2 b0 a0 b2 p20 h20
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

end RegularSupport
