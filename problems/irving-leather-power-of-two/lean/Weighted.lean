import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Arithmetic of the weighted order-eight comparison. The finite rank bounds
are explicit parameters. This file does not construct a rotation poset.
-/
namespace IrvingLeather.Weighted
noncomputable section

set_option maxHeartbeats 1200000

def score (t u v w : ℤ) (x : ℝ) : ℝ :=
  1 + t*x + u*x^2 + v*x^3 + w*x^4

/-- Five numerical regions covering the ranks below twelve. Here m is
the mass including the empty antichain and d counts swaps on a cut chain. -/
def region (m t w d : ℤ) : Prop :=
  (m ≤ 252 ∧ w ≤ 4) ∨
  (m ≤ 258 ∧ w ≤ 17 ∧ w + 3 ≤ d) ∨
  (m ≤ 267 ∧ ((w ≤ 9 ∧ 10 ≤ d ∧ 17 ≤ t) ∨ (w ≤ 10 ∧ 14 ≤ d ∧ 20 ≤ t) ∨
    (w ≤ 12 ∧ 16 ≤ d ∧ 21 ≤ t) ∨ (w ≤ 14 ∧ 18 ≤ d ∧ 22 ≤ t) ∨ (w ≤ 16 ∧ 20 ≤ d ∧ 23 ≤ t))) ∨
  (m ≤ 266 ∧ 23 ≤ t ∧ w ≤ 17 ∧ 20 ≤ d) ∨
  (m ≤ 254 ∧ w ≤ 22 ∧ w + 4 ≤ d ∧ 22 ≤ d)

private theorem cubic (a b c d y : ℝ) (hy : 0 ≤ y) (ha : 1 ≤ a) (hd : 0 ≤ d)
    (cases' : (0 ≤ b ∧ 0 ≤ c) ∨
              (-5 ≤ b ∧ 8 ≤ c) ∨
              (2 ≤ a ∧ -6 ≤ b ∧ 5 ≤ c) ∨
              (7 ≤ b ∧ -2 ≤ c ∧ 3 ≤ d)) :
    0 < a + b*y + c*y^2 + d*y^3 := by
  have hy2 := sq_nonneg y
  have hy3 := pow_nonneg hy 3
  have hdy := mul_nonneg hd hy3
  rcases cases' with ⟨b₁,c₁⟩ | ⟨b₂,c₂⟩ | ⟨a₃,b₃,c₃⟩ | ⟨b₄,c₄,d₄⟩
  · linarith only [ha, mul_nonneg b₁ hy, mul_nonneg c₁ hy2, hdy]
  · linarith only [ha, mul_le_mul_of_nonneg_right b₂ hy,
        mul_le_mul_of_nonneg_right c₂ hy2, hdy, sq_nonneg (16*y-5)]
  · linarith only [a₃, mul_le_mul_of_nonneg_right b₃ hy,
        mul_le_mul_of_nonneg_right c₃ hy2, hdy, sq_nonneg (5*y-3)]
  · have hk : 0 ≤ 7 - 2*y + 3*y^2 := by linarith only [sq_nonneg (3*y-1)]
    linarith only [ha, mul_le_mul_of_nonneg_right b₄ hy,
        mul_le_mul_of_nonneg_right c₄ hy2, mul_le_mul_of_nonneg_right d₄ hy3,
        mul_nonneg hy hk]

theorem weightedStrict (t u v w d : ℤ) (x : ℝ) (hx : 1 ≤ x)
    (hd : 0 ≤ d) (ht : d ≤ t) (link : v + d ≤ u + 2*w)
    (bound : region (1+t+u+v+w) t w d) :
    score t u v w x < score 28 114 100 25 x := by
  let a : ℤ := 267-t-u-v-w
  let b : ℤ := 389-u-2*v-3*w
  let c : ℤ := 175-v-3*w
  let e : ℤ := 25-w
  have h :
      1 ≤ a ∧ 0 ≤ e ∧ ((0 ≤ b ∧ 0 ≤ c) ∨ (-5 ≤ b ∧ 8 ≤ c) ∨
      (2 ≤ a ∧ -6 ≤ b ∧ 5 ≤ c) ∨ (7 ≤ b ∧ -2 ≤ c ∧ 3 ≤ e)) := by
    dsimp [a, b, c, e]
    unfold region at bound
    rcases bound with h | h | h | h | h <;> omega
  have h' :
      1 ≤ (a : ℝ) ∧ 0 ≤ (e : ℝ) ∧
      ((0 ≤ (b : ℝ) ∧ 0 ≤ (c : ℝ)) ∨ (-5 ≤ (b : ℝ) ∧ 8 ≤ (c : ℝ)) ∨
       (2 ≤ (a : ℝ) ∧ -6 ≤ (b : ℝ) ∧ 5 ≤ (c : ℝ)) ∨
       (7 ≤ (b : ℝ) ∧ -2 ≤ (c : ℝ) ∧ 3 ≤ (e : ℝ))) := by
    exact_mod_cast h
  have hpos := cubic a b c e (x-1) (sub_nonneg.mpr hx) h'.1 h'.2.1 h'.2.2
  have diff :
      score 28 114 100 25 x - score t u v w x =
      x * ((a:ℝ) + (b:ℝ)*(x-1) + (c:ℝ)*(x-1)^2 + (e:ℝ)*(x-1)^3) := by
    unfold score
    dsimp [a, b, c, e]
    push_cast
    ring
  exact sub_pos.mp (diff.symm ▸ mul_pos (show 0 < x by linarith) hpos)

/-- The integer link-sum step after multiplying all incidences by two. -/
theorem sumLinks (u v w d covers : ℤ) (hc : d ≤ covers)
    (h : 2*(3*v) ≤ 3*(2*u + 4*w - 2*covers)) : v+d ≤ u+2*w := by omega

/-- Contracting the double sends the indicated ray back into [1,2]. -/
def next (x : ℝ) : ℝ := 2 - 2/(1+x)^2

theorem nextRange (x : ℝ) (hx : 1 ≤ x) : 1 ≤ next x ∧ next x ≤ 2 := by
  have h : 0 < (1+x)^2 := pow_pos (by linarith) 2
  unfold next
  constructor
  · have aux : 2 / (1+x)^2 ≤ 1 := by
      apply (div_le_iff₀ h).mpr
      nlinarith only [hx, sq_nonneg x]
    linarith
  · linarith [div_nonneg (show (0:ℝ) ≤ 2 by norm_num) h.le]

theorem swapFactor (x : ℝ) (hx : 1 ≤ x) :
    1 + (x^2 + 2*x - 1)/(1+x)^2 = next x := by
  have h : 1 + x ≠ 0 := by linarith
  unfold next
  field_simp
  ring

theorem eventFactor (x : ℝ) (hx : 1 ≤ x) (r : ℕ) (hr : 2 ≤ r) :
    1 + (x^2 + 2*x - 1)/(1+x)^r ≤ next x := by
  rw [← swapFactor x hx]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_left
  · nlinarith [sq_nonneg x]
  · exact pow_pos (by linarith) 2
  · exact pow_le_pow_right₀ (by linarith) hr

def iterate (n : ℕ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k+1 => fun x => (1+x)^(n*2^k) * iterate n f k (next x)

theorem propagate (n : ℕ) (p q : ℝ → ℝ) (h : ∀ z : ℝ, 1 ≤ z → p z ≤ q z)
    (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    iterate n p k x ≤ iterate n q k x := by
  induction k generalizing x with
  | zero => exact h x hx
  | succ k ih =>
    simp only [iterate]
    exact mul_le_mul_of_nonneg_left (ih _ (nextRange x hx).1)
      (pow_nonneg (by linarith) _)

#print axioms weightedStrict
#print axioms sumLinks
#print axioms nextRange
#print axioms swapFactor
#print axioms eventFactor
#print axioms propagate
end
end IrvingLeather.Weighted
