import Prophet58.RebateSpace
import Prophet58.StripTime

/-! The temporal interpolation inequality of the three-slot calculation
is independent of the spatial profiles. Use it here with the new price. -/
namespace Prophet58.Rebate
noncomputable section
open Pair (interp)
open Strip (evalTime diff)

theorem form_time (a u : ℕ → ℕ → ℝ) (i : ℕ) (g x : ℝ) :
    form (evalTime a x) (evalTime u x) i g =
      interp (fun r => form (a r) (u r) i g) x := by
  simp only [form,evalTime,interp,diff]
  ring

end
end Prophet58.Rebate
