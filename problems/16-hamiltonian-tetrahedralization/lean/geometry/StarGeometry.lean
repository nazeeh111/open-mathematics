import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Real-coordinate parts of the construction. The first lemma takes the
endpoints of the old diagonal as a basis in the plane. In the last
lemma the pole is the origin, and a point with projected coordinates
(a,b) and inverse depth A has spatial coordinates (a/A,b/A,1/A).
-/
namespace StarGeometry

theorem newEar (u v s t : ℝ) (hu : u < 0) (hc : u+v < 1)
    (hs : 0 < s) (hsmall : s < -u) (ht : 2-u-v < t) :
    0 < t ∧ 1 < s+t ∧
    ∀ r : ℝ, 0 ≤ r → (1-r)*(u+v) + r*(s+t) = 1 →
      (1-r)*u + r*s < 0 := by
  refine ⟨by linarith, by linarith, ?_⟩
  intro r hr eq
  have h : 2*r < 1 := by
    by_contra hn
    have he := mul_nonneg (show 0 ≤ 2*r-1 by linarith)
      (show 0 ≤ s+t-(u+v) by linarith)
    linarith
  have hi := mul_neg_of_pos_of_neg (show 0 < 1-2*r by linarith) hu
  have hj := mul_nonpos_of_nonneg_of_nonpos hr (show u+s ≤ 0 by linarith)
  linarith

theorem choices (u v : ℝ) (hu : u < 0) :
    ∃ s t : ℝ, 0 < s ∧ s < -u ∧ 2-u-v < t := by
  exact ⟨-u/2,3-u-v, by linarith, by linarith, by linarith⟩

/-- In the chart x=(0,0,1), the second projection is (a/h,b/h). -/
theorem otherPole (a b h : ℝ) (hh : 0 < h) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      a/(1+h) = r*(a/h) ∧ b/(1+h) = r*(b/h) ∧
      1/(1+h) = 1-r := by
  have h1 : 0 < 1+h := by linarith
  refine ⟨h/(1+h),div_pos hh h1,(div_lt_one h1).2 (by linarith),?_⟩
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

/-- A strict supporting plane through x and b forces a strict Radon
intersection at every allowed ear. The plane evaluates to one at x,b,
to less than one at a,c and to zero at the origin. -/
theorem earCross (a₁ a₂ b₁ b₂ c₁ c₂ A B C X s t U V : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hX : 0 < X)
    (hs : 0 < s) (ht : 0 < t) (hsum : 1 < s+t)
    (h₁ : b₁ = s*a₁ + t*c₁) (h₂ : b₂ = s*a₂ + t*c₂)
    (ha : U*a₁ + V*a₂ + X < A) (hb : U*b₁ + V*b₂ + X = B)
    (hc : U*c₁ + V*c₂ + X < C) :
    ∃ α γ β ξ π : ℝ, 0 < α ∧ 0 < γ ∧ 0 < β ∧ 0 < ξ ∧ 0 < π ∧
      α+γ = 1 ∧ β+ξ+π = 1 ∧
      α*(a₁/A) + γ*(c₁/C) = β*(b₁/B) ∧
      α*(a₂/A) + γ*(c₂/C) = β*(b₂/B) ∧
      α/A + γ/C = β/B + ξ/X := by
  let D := s*A+t*C
  have hd : 0 < D := add_pos (mul_pos hs hA) (mul_pos ht hC)
  have hw : 0 < (s+t-1)*X := mul_pos (sub_pos.mpr hsum) hX
  have hp : 0 < D-B-(s+t-1)*X := by
    rw [h₁,h₂] at hb
    unfold D
    linarith only [hb,mul_lt_mul_of_pos_left ha hs,mul_lt_mul_of_pos_left hc ht]
  refine ⟨s*A/D,t*C/D,B/D,(s+t-1)*X/D,(D-B-(s+t-1)*X)/D,
    div_pos (mul_pos hs hA) hd, div_pos (mul_pos ht hC) hd, div_pos hB hd,
    div_pos hw hd, div_pos hp hd,?_,?_,?_,?_,?_⟩
  · rw [← add_div]; exact div_self hd.ne'
  · field_simp
  · rw [h₁]; field_simp; ring
  · rw [h₂]; field_simp; ring
  · field_simp; ring

#print axioms newEar
#print axioms choices
#print axioms otherPole
#print axioms earCross
end StarGeometry
