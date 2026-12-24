import Cubic.IrregularData

/-! Integer contractions for the graph and the five comparison bicliques. -/
noncomputable section
namespace Cubic.Irregular
open Finset

noncomputable def six (f : Fin 6 → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

noncomputable def z : ℕ := six fun i => six fun j => six fun k =>
  entry i j * entry j k * entry i k * six (entry j) * six (entry k) ^ 2

noncomputable def k₁ (s : ℕ) : ℕ := six fun i => six (entry i) ^ s
noncomputable def k₂ (s : ℕ) : ℕ := six fun i => six fun j =>
  (six fun t => entry i t * entry j t) ^ s
noncomputable def k₃ (s : ℕ) : ℕ := six fun i => six fun j => six fun k =>
  (six fun t => entry i t * entry j t * entry k t) ^ s

noncomputable def P : ℕ := k₂ 3 ^ 4 * k₃ 4 ^ 2 * k₂ 4 ^ 3 * k₁ 3 ^ 8 * k₁ 4 ^ 12

set_option maxHeartbeats 4000000 in
/-- The kernel checks both endpoints, including all powers, on natural numbers. -/
theorem arithmetic : 0 < P ∧
    (2 ^ 135 + 2008) * P ≤ 2 ^ 135 * z ^ 24 ∧
    2 ^ 135 * z ^ 24 < (2 ^ 135 + 2009) * P := by
  decide

end Cubic.Irregular
