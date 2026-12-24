import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Transfer the local and global moment estimates to a growing
budget. u t b uses the strict bound independence number < b. -/
namespace CubeTree.Iteration

def factor (x : ℚ) := (65 + 30*x + 20*x^2 + 10*x^3 + 3*x^4) / 128
def stabilize (x : ℚ) := x * factor x

theorem factor_mono {x y : ℚ} (hx : 0 ≤ x) (h : x ≤ y) :
    factor x ≤ factor y := by
  unfold factor
  gcongr

theorem stabilize_mono {x y : ℚ} (hx : 0 ≤ x) (h : x ≤ y) :
    stabilize x ≤ stabilize y := by
  have h0 := factor_mono (x := 0) (by decide) hx
  have pos : 0 ≤ factor 0 := by norm_num [factor]
  exact mul_le_mul h (factor_mono hx h) (pos.trans h0) (hx.trans h)

/-- Rational upper endpoints, rounded upwards at each step. -/
theorem thirteen (u : ℕ → ℚ) (nn : ∀ n, 0 ≤ u n)
    (step : ∀ n, u (n+1) ≤ stabilize (u n)) (start : u 0 ≤ 39/40) :
    u 13 ≤ 1/100 := by
  have h0 : u 0 ≤ 975000/1000000 := start.trans (by norm_num)
  have h1 : u 1 ≤ 953993/1000000 :=
    ((step 0).trans (stabilize_mono (nn 0) h0)).trans (by norm_num [stabilize,factor])
  have h2 : u 2 ≤ 916646/1000000 :=
    ((step 1).trans (stabilize_mono (nn 1) h1)).trans (by norm_num [stabilize,factor])
  have h3 : u 3 ≤ 853084/1000000 :=
    ((step 2).trans (stabilize_mono (nn 2) h2)).trans (by norm_num [stabilize,factor])
  have h4 : u 4 ≤ 752746/1000000 :=
    ((step 3).trans (stabilize_mono (nn 3) h3)).trans (by norm_num [stabilize,factor])
  have h5 : u 5 ≤ 612450/1000000 :=
    ((step 4).trans (stabilize_mono (nn 4) h4)).trans (by norm_num [stabilize,factor])
  have h6 : u 6 ≤ 447829/1000000 :=
    ((step 5).trans (stabilize_mono (nn 5) h5)).trans (by norm_num [stabilize,factor])
  have h7 : u 7 ≤ 292015/1000000 :=
    ((step 6).trans (stabilize_mono (nn 6) h6)).trans (by norm_num [stabilize,factor])
  have h8 : u 8 ≤ 172784/1000000 :=
    ((step 7).trans (stabilize_mono (nn 7) h7)).trans (by norm_num [stabilize,factor])
  have h9 : u 9 ≤ 95619/1000000 :=
    ((step 8).trans (stabilize_mono (nn 8) h8)).trans (by norm_num [stabilize,factor])
  have h10 : u 10 ≤ 50843/1000000 :=
    ((step 9).trans (stabilize_mono (nn 9) h9)).trans (by norm_num [stabilize,factor])
  have h11 : u 11 ≤ 26446/1000000 :=
    ((step 10).trans (stabilize_mono (nn 10) h10)).trans (by norm_num [stabilize,factor])
  have h12 : u 12 ≤ 13597/1000000 :=
    ((step 11).trans (stabilize_mono (nn 11) h11)).trans (by norm_num [stabilize,factor])
  have h13 : u 13 ≤ 6949/1000000 :=
    ((step 12).trans (stabilize_mono (nn 12) h12)).trans (by norm_num [stabilize,factor])
  exact h13.trans (by norm_num)

theorem crossing (mx vx rem : ℚ) (sq : mx^2 ≤ 4 * (5/100 : ℚ))
    (loss : vx ≤ 10/100) (cone : (1-mx-vx)/16 ≤ 1-rem) : rem ≤ 39/40 := by
  nlinarith [sq_nonneg (mx-1/2)]

theorem double (u : ℕ → ℕ → ℚ) (nn : ∀ i b, 0 ≤ u i b)
    (step : ∀ i b, u (i+1) b ≤ stabilize (u i b))
    (cross : ∀ i b, 0 < b → u i b ≤ 1/100 → u (i+1) (2*b) ≤ 39/40)
    (base : u 0 1 ≤ 1/100) (t : ℕ) :
    u (14*t) (2^t) ≤ 1/100 := by
  induction t with
  | zero => simpa using base
  | succ t ih =>
    have start := cross (14*t) (2^t) (Nat.pow_pos (by decide)) ih
    have main := thirteen (fun j => u (14*t+1+j) (2*2^t)) (fun j => nn _ _)
      (fun j => step (14*t+1+j) _) start
    rw [show 14*t.succ = 14*t+1+13 by omega,pow_succ',Nat.add_assoc]
    exact main

theorem tail (u : ℕ → ℚ) (nn : ∀ n, 0 ≤ u n)
    (step : ∀ n, u (n+1) ≤ stabilize (u n)) (start : u 0 ≤ 1/100) (t : ℕ) :
    u t ≤ 1/100 ∧ u t ≤ (1/100)*(13/25)^t := by
  induction t with
  | zero => simpa using start
  | succ t ih =>
    have f : factor (u t) ≤ 13/25 :=
      (factor_mono (nn t) ih.1).trans (by norm_num [factor])
    have h := (step t).trans (mul_le_mul_of_nonneg_left f (nn t))
    refine ⟨?_,?_⟩
    · linarith [ih.1]
    · rw [pow_succ, ← mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_right ih.2 (by norm_num))

end CubeTree.Iteration
