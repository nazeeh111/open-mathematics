import Balance

/-! Arithmetic of the balanced signs, rank intervals, and inserted levels. -/
namespace Balance.Independent

/-- The required probability mixture, with integer denominators cleared. -/
theorem mixture (D : ℤ) (hd : 2 ≤ D) :
    0 < 2*(D-1)^2 ∧ 2*(D-1)^2 < (D^2-1)+(D-1)^2 ∧
      2*(D-1)^2*(D^2-1) -
        ((D^2-1)+(D-1)^2-2*(D-1)^2)*(D-1)^2 =
        ((D^2-1)+(D-1)^2)*(D-1)^2 := by
  refine ⟨?_, ?_, by ring⟩
  · have hp : 0 < D-1 := by omega
    exact mul_pos (by decide) (pow_pos hp _)
  · linarith

/-- The conditional means multiplied by six are t+2 and 3t. -/
theorem half_average (t : ℤ) :
    t*(t+2) + (t-2)*(3*t) = 2*(t-1)*(2*t) := by ring

/-- Evaluate the digit construction after clearing the denominators. -/
theorem exact_template (t L W M dist total : ℤ)
    (h : M = L*W) (hl : 0 < L) (goal : 3*total = L*t^2)
    (hcalc : 3*dist*L^2 = M*W*(t^2*L*(L^2-1)+3*total)) :
    3*dist = (t*M)^2 := by
  apply mul_right_cancel₀ (ne_of_gt (pow_pos hl 2))
  rw [hcalc, goal, h]
  ring

theorem slopes (P m m' U q k : ℤ) :
    U*q - P*(2*(k-q)*m + 2*q*m') +
      q*(2*P*m'-U) + (k-q)*(2*P*m) = 0 := by ring

/-- Increasing both active counts once produces a step independent of q. -/
theorem level_step (q k i j v v' c : ℤ) :
    (q-i+v) + (k-q-j-c+v') = k+(v+v'-i-j-c) := by ring

/-- Equal time-label changes cancel for an oppositely oriented pair. -/
theorem cancellation {α : Type*} (s : Finset α) (u v : α → ℤ) (a : ℤ)
    (h : ∑ i ∈ s, u i = ∑ i ∈ s, v i) :
    ∑ i ∈ s, (a*u i - a*v i) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h, sub_self]

/-- The cost of omitting a small portion of the shifts. -/
theorem count (n e h b q r : ℚ)
    (hn : 0 ≤ n) (he : 0 ≤ e) (hsmall : e ≤ 2*q*n)
    (hf : h = (n-e)/2) (hq : 0 ≤ q) (hrem : r ≤ q*n)
    (budget : h-b ≤ e + 2*q*(h+e) + 9*q*h + r) :
    (1-100*q)*n/2 ≤ b := by
  have hp := mul_nonneg hq he
  have hp' := mul_nonneg hq hn
  rw [hf] at budget
  linarith

end Balance.Independent
