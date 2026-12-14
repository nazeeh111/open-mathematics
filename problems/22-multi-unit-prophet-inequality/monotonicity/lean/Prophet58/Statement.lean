import Prophet58.Selections
import Prophet58.Calibrated
import Prophet58.ThreeUpper

/-!
Statements in the product-law model, with maximization over
measurable adaptive decisions and the top-k subset on the realized word.
-/

namespace Prophet58.IID
noncomputable section
open MeasureTheory

theorem first_drop (k : ℕ) :
    requested (k+1) (k+1) ≤ ratioInf (k+1) (k+1) - ratioInf (k+1) (k+2) := by
  rw [original le_rfl, original (Nat.le_succ _)]
  exact first_step k

theorem two_three :
    93365316980676836627063622/10^26 < ratioInf 2 3 ∧
    ratioInf 2 3 < 93365316980676836627063623/10^26 ∧
    requested 2 3 ≤ ratioInf 2 3 - ratioInf 2 4 := by
  rw [original (show 2 ≤ 3 by decide),original (show 2 ≤ 4 by decide)]
  exact ⟨Three.enclosure.1,Three.enclosure.2,Three.second_step⟩

theorem original_transfer (k m : ℕ) :
    ∃ C : Calibration k m,
      (∀ L : Law,
        ((m:ℝ)+2)*ratioInf (k+1) (k+m+3)*
          (∫ w, sSup (topKSums w (k+1)) ∂draws L (k+m+2)) +
        mean L * (deficit C.t - cost (m+2) C.t)
        ≤ (m+2:ℝ)*sSup (rewards L (k+m+2) (k+1))) ∧
      (let z := deficit C.t - cost (m+2) C.t
       ratioInf (k+1) (k+m+3) + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤
         ratioInf (k+1) (k+m+2)) := by
  obtain ⟨C,r,_,h⟩ := simultaneous_transfer k m
  have hs : k+1 ≤ k+m+2 := by omega
  have hl : k+1 ≤ k+m+3 := by omega
  refine ⟨C,?_,?_⟩
  · intro L
    rw [original hl,original_prophet L hs,(optimal L _ _).csSup_eq]
    exact r L
  · dsimp only
    rw [original hs,original hl]
    exact h

end
end Prophet58.IID
