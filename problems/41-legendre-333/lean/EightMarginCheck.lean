import EightMargins

/-! Kernel calculation and its consequences for every row of the table. -/
namespace Legendre.EightMargins
set_option maxRecDepth 40000
set_option maxHeartbeats 25000000

theorem certified : pairs.all (fun p => passed p.1 p.2) = true := by
  decide +kernel

theorem separate {a b : Record} (p : (a,b) ∈ pairs) {u : N} (hu : u ≠ 0) :
    ((∀ i, corr (entry a.1) i % 3 = corr (entry a.1) (u*i) % 3) → u=1 ∨ u= -1) ∧
    ((∀ i, corr (entry b.1) i % 3 = corr (entry b.1) (u*i) % 3) → u=1 ∨ u= -1) ∧
    ¬ (∀ i, corr (entry a.1) i % 3 = corr (entry b.1) (u*i) % 3) := by
  refine separate_of_test ?_ hu
  exact extract_result pairs certified p

end Legendre.EightMargins
