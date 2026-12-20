import Direct.AnchorAnd

/-! The 26-variable counterexample with exact rational probabilities. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

def fallback : Finset (Fin 26) := {0,1,2,3,4}

theorem fallback_size : fallback.card = 5 := by
  decide

theorem point26 : level 26 21 = 65780 / 2147483648 := by
  have hc : Nat.choose 26 21 = 65780 := by
    rw [← Nat.choose_symm (show 21 ≤ 26 by decide)]
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide
  unfold level
  rw [hc]
  norm_num

/-- A tree and an anchor-dependent batch of five fresh probes. Its probability
of needing more than twenty additional zero pins exceeds the published bound. -/
theorem counterexample :
    ∃ (t : UniformBarrier.Tree (Fin 26)) (q : Input (Fin 26) → Finset (Fin 26)),
    t.leaves = 27 ∧ (∀ a, (q a).card = 5) ∧
      (t.leaves : ℚ) / 2^20 < ratMass (fun w => difficult t 21 w.1 w.2 (q w.1)) := by
  let S : Finset (Fin 26) := univ
  have hS : S.card = 26 := by simp [S]
  have hs : (chain S.toList).leaves = 27 := by simp [chain_size,hS]
  refine ⟨chain S.toList,batch S fallback,hs,?_,?_⟩
  · exact fun a => (batch_size _ _ _).trans fallback_size
  have cap : 21 + fallback.card = S.card := by rw [fallback_size,hS]
  apply lt_of_lt_of_le _ (and_tail S fallback 21 cap)
  rw [hs,hS,point26]
  norm_num

end Direct.Anchor
