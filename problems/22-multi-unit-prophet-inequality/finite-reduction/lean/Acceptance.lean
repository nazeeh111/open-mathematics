import Split
import Mathlib.Tactic.NormNum

/-! Type checks from a separate module for the tree calculation. -/
open Prophet58.Split

example (t : Policy) (h : legal t) (M q y : ℝ) (hq : 0 ≤ q) :
    target M q y t + q * (credit t - cost M y t) ≤ short M q y t :=
  coverage M q hq t h y

example (n M r q B : ℝ) (hn : 0 ≤ n) (hq : 0 ≤ q)
    (t : Policy) (ht : legal t)
    (h : M * (r * B) ≤ target M q M t)
    (b : B ≤ n*q) (c : cost M M t ≤ credit t) :
    M*n*(r*B) + (credit t - cost M M t)*B ≤ n*short M q M t :=
  transfer M n q r B hn hq t ht h b c

/-- The coefficient of the correction cannot in general be doubled. -/
theorem sharpCoefficient :
    let t := Policy.forced 3 2
    ¬ (target 4 1 1 t + 2 * (credit t - cost 4 1 t) ≤ short 4 1 1 t) := by
  simp only [target, credit, cost, short]
  norm_num

#print axioms Prophet58.Split.coverage
#print axioms Prophet58.Split.transfer
#print axioms sharpCoefficient
