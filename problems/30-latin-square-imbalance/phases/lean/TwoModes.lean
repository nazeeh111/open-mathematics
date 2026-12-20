import Balance
import Mathlib.Data.Real.Basic

/-! Bounds for the phase system and the response of the two orientations.
The Fourier calculations in the article supply the quadratic inequality
and the moment equations used here. -/
namespace Balance.Phases
open Finset
noncomputable section
variable {X : Type*} [Fintype X]

def dot (a b : X → ℝ) : ℝ := ∑ i, a i * b i

def mode (a b : X → ℝ) (x : X → ℝ) : ℝ :=
  ∑ i, ∑ j, (a i*a j + b i*b j)*x i*x j

theorem mode_sum (a b x : X → ℝ) :
    mode a b x = dot a x ^ 2 + dot b x ^ 2 := by
  unfold mode dot
  simp only [pow_two, sum_mul, mul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem first_mode_bound (a b : X → ℝ) (M : ℝ)
    (hn : ∀ x, a x ^ 2 + b x ^ 2 = 1)
    (hq : ∀ x : X → ℝ, mode a b x ≤ M * dot x x) :
    (Fintype.card X : ℝ) ≤ 2*M ∨ Fintype.card X = 0 := by
  by_cases h : Fintype.card X = 0
  · exact .inr h
  left
  have card : dot a a + dot b b = (Fintype.card X : ℝ) := by
    unfold dot
    rw [← sum_add_distrib]
    simp only [← pow_two, hn, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hp : 0 < dot a a + dot b b := by
    rw [card]
    exact_mod_cast Nat.pos_of_ne_zero h
  have ha := hq a
  have hb := hq b
  rw [mode_sum] at ha hb
  rw [← card]
  apply le_of_mul_le_mul_right _ hp
  nlinarith [sq_nonneg (dot a a - dot b b), sq_nonneg (dot a b), sq_nonneg (dot b a)]

/-- Positive integer multiplicity on the primitive characters must be one
once the inverse formula has given an upper bound strictly below two. -/
theorem single_primitive {u : ℕ} {B : ℝ} (hm : (u : ℝ) = B)
    (hp : 0 < B) (hs : B < 2) : u = 1 ∧ B = 1 := by
  have h₁ : 0 < u := by exact_mod_cast (show (0 : ℝ) < u by linarith)
  have h₂ : u < 2 := by exact_mod_cast (show (u : ℝ) < 2 by linarith)
  have hu : u = 1 := by omega
  exact ⟨hu, by rw [← hm, hu]; norm_num⟩

theorem rank_factor {p n m : ℕ} (h : 1 < p)
    (hf : m*p^2 + p^n = p^2) : n = 2 ∧ m = 0 := by
  have hp : 0 < p^n := pow_pos (by omega) _
  have hz : m = 0 := by
    by_contra hh
    have : 1*p^2 ≤ m*p^2 := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [hz,zero_mul,zero_add] at hf
  exact ⟨(pow_right_strictMono₀ h).injective hf, hz⟩

/-- Normalization of the folded distance in the exceptional cases. The
rank contribution from k channels has the correct leading mean exactly
when the corresponding phase profile has its prescribed sum. -/
theorem collision_mean (S k : ℝ) :
    2*S + 2*(k/6) - k/6 - k/6 = k/3 ↔ S = k/6 := by
  constructor <;> intro h <;> linarith

theorem signed_constant (k s t u v : ℝ)
    (hs : s = k/6) (ht : t = k/6) (hu : u = k/6) (hv : v = k/6) :
    2*s + 2*t - u - v = k/3 := by linarith

/-- The analogue for folded vectors of an antipodal code. -/
theorem folded_code (k : ℝ) (r s t u d : X → ℝ)
    (hd : ∀ i, d i = 2 * r i + 2 * s i - t i - u i)
    (hr : ∑ i, r i = k/6) (hs : ∑ i, s i = k/6)
    (ht : ∑ i, t i = k/6) (hu : ∑ i, u i = k/6) :
    ∑ i, d i = k/3 := by
  simp_rw [hd]
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  exact signed_constant _ _ _ _ _ hr hs ht hu

end
end Balance.Phases
