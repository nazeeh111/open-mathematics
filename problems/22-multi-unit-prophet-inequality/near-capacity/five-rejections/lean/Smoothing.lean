import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace BernoulliSmoothing

noncomputable section

/-- Expected test of a binomial count, expressed by conditioning on one hit. -/
def avg : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, f => f 0
  | n+1, p, f => (1-p) * avg n p f + p * avg n p (fun j => f (j+1))

def delta (f : ℕ → ℝ) (j : ℕ) : ℝ := f (j+1) - f j

theorem avg_delta (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    avg n p (delta f) = avg n p (fun j => f (j+1)) - avg n p f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change (1-p) * avg n p (delta f) +
      p * avg n p (delta fun j => f (j+1)) = _
    rw [ih, ih]
    simp only [avg]
    ring

/-- For any differentiable probability parameter, differentiate the binomial average. -/
theorem avg_deriv (n : ℕ) (f : ℕ → ℝ) {P : ℝ → ℝ} {s dp : ℝ}
    (hP : HasDerivAt P dp s) :
    HasDerivAt (fun x => avg (n+1) (P x) f)
      ((n+1 : ℕ) * dp * avg n (P s) (delta f)) s := by
  induction n generalizing f with
  | zero =>
    have h := (((hasDerivAt_const s (1 : ℝ)).sub hP).mul
      (hasDerivAt_const s (f 0))).add (hP.mul (hasDerivAt_const s (f 1)))
    convert h using 1
    simp [avg, delta]
    ring
  | succ n ih =>
    have h := (((hasDerivAt_const s (1 : ℝ)).sub hP).mul (ih f)).add
       (hP.mul (ih (fun j => f (j+1))))
    convert h using 1
    have hd : avg (n+1) (P s) (delta f) =
        (1-P s) * avg n (P s) (delta f) +
          P s * avg n (P s) (delta fun j => f (j+1)) := rfl
    have hdiff := avg_delta (n+1) (P s) f
    have heq : avg (n+1) (P s) (fun j => f (j+1)) =
        avg (n+1) (P s) f + avg (n+1) (P s) (delta f) := by linarith
    rw [heq, hd]
    push_cast
    ring

def p (n : ℕ) (intensity s : ℝ) : ℝ :=
  intensity / ((n : ℝ) + 1) * (1 - s / ((n : ℝ) + 2))

def z (n : ℕ) (intensity s : ℝ) : ℝ := s * intensity / ((n : ℝ) + 2)

def testAlong (n : ℕ) (intensity : ℝ) (f : ℕ → ℝ) (s : ℝ) : ℝ :=
  (1-z n intensity s) * avg (n+1) (p n intensity s) f +
    z n intensity s * avg (n+1) (p n intensity s) (fun j => f (j+1))

/-- Redistribute the fixed mean of n+1 identical Bernoulli variables onto n+2.
The derivative is the average second difference times the positive prefactor. -/
theorem smoothing_derivative (n : ℕ) (intensity s : ℝ) (f : ℕ → ℝ) :
    HasDerivAt (testAlong n intensity f)
      (intensity^2 * (1-s) / (((n : ℝ)+1) * ((n : ℝ)+2)) *
        avg n (p n intensity s) (delta (delta f))) s := by
  have hp : HasDerivAt (p n intensity)
      (-(intensity / ((n : ℝ)+1) / ((n : ℝ)+2))) s := by
    unfold p
    convert ((hasDerivAt_const s (1 : ℝ)).sub
      ((hasDerivAt_id s).div_const ((n : ℝ)+2))).const_mul
        (intensity / ((n : ℝ)+1)) using 1
    ring
  have hz : HasDerivAt (z n intensity) (intensity / ((n : ℝ)+2)) s := by
    unfold z
    convert ((hasDerivAt_id s).mul_const intensity).div_const ((n : ℝ)+2) using 1
    ring
  have h := (((hasDerivAt_const s (1 : ℝ)).sub hz).mul (avg_deriv n f hp)).add
    (hz.mul (avg_deriv n (fun j => f (j+1)) hp))
  unfold testAlong
  convert h using 1
  have hdiff := avg_delta (n+1) (p n intensity s) f
  have heq : avg (n+1) (p n intensity s) (fun j => f (j+1)) =
      avg (n+1) (p n intensity s) f + avg (n+1) (p n intensity s) (delta f) := by linarith
  rw [heq]
  have hsecond := avg_delta n (p n intensity s) (delta f)
  have hshift : avg n (p n intensity s) (delta fun j => f (j+1)) =
      avg n (p n intensity s) (delta f) + avg n (p n intensity s) (delta (delta f)) := by
    change avg n (p n intensity s) (fun j => delta f (j+1)) = _
    linarith
  rw [hshift]
  have havg : avg (n+1) (p n intensity s) (delta f) =
      (1-p n intensity s) * avg n (p n intensity s) (delta f) +
        p n intensity s * avg n (p n intensity s) (delta fun j => f (j+1)) := rfl
  rw [havg, hshift]
  unfold p z
  push_cast
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

def capped (r j : ℕ) : ℝ := (min r j : ℕ)

def pointMass (r j : ℕ) : ℝ := if j + 1 = r then 1 else 0

theorem capped_delta (r j : ℕ) :
    delta (capped r) j = if j < r then 1 else 0 := by
  by_cases h : j < r
  · simp [delta, capped, h, min_eq_right (show j+1 ≤ r by omega),
      min_eq_right (Nat.le_of_lt h)]
  · have hj : r ≤ j := by omega
    simp [delta, capped, h, min_eq_left hj, min_eq_left (show r ≤ j+1 by omega)]

theorem capped_second (r : ℕ) :
    delta (delta (capped r)) = fun j => -pointMass r j := by
  funext j
  change delta (capped r) (j+1) - delta (capped r) j = _
  simp only [capped_delta, pointMass]
  by_cases h : j+1 = r
  · have hj : j < r := by omega
    have hlt : ¬ j+1 < r := by omega
    simp [h, hj, hlt]
  · by_cases hj : j < r
    · have hlt : j+1 < r := by omega
      simp [h, hj, hlt]
    · have hlt : ¬ j+1 < r := by omega
      simp [h, hj, hlt]

theorem avg_neg (n : ℕ) (p₀ : ℝ) (f : ℕ → ℝ) :
    avg n p₀ (fun j => -f j) = -avg n p₀ f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg, ih]
    ring

/-- Derivative of the capped expectation, with n+1 identical original coordinates.
The binomial average on the right is the probability of exactly r-1 hits for r > 0. -/
theorem capped_smoothing_derivative (n r : ℕ) (intensity s : ℝ) :
    HasDerivAt (testAlong n intensity (capped r))
      (-(intensity^2 * (1-s) / (((n : ℝ)+1) * ((n : ℝ)+2))) *
        avg n (p n intensity s) (pointMass r)) s := by
  have h := smoothing_derivative n intensity s (capped r)
  rw [capped_second, avg_neg, mul_neg, ← neg_mul] at h
  exact h

end

end BernoulliSmoothing
