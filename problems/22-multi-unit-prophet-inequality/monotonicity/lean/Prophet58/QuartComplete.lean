import Prophet58.RebateFinish
import Prophet58.QuartData
import Prophet58.RebateData
import Prophet58.MomentData

/-! Full proof in the original i.i.d. experiment, including all finite
witness arithmetic. The proof uses the loss subdivision but no general deletion-cost table. -/

namespace Prophet58.IID
noncomputable section
open Filter Topology

theorem four_choice {T : ℕ} (h : 4 ≤ T) :
    1/(50*T*(T-3:ℝ)) < ratioInf 4 T - ratioInf 4 (T+1) := by
  rw [original h,original (show 4 ≤ T+1 by omega)]
  exact Rebate.drop Moment.Jet.checked Quart.checked Rebate.complete h

theorem four_finite {T : ℕ} (h : 4 ≤ T) (u : T ≤ 118) :
    1/(16*T*(T-3:ℝ)) < ratioInf 4 T - ratioInf 4 (T+1) := by
  rw [original h,original (show 4 ≤ T+1 by omega)]
  exact Quart.compare Quart.checked h u

theorem four_first :
    1/16 < 4*(ratioInf 4 4-ratioInf 4 5) ∧
    4*(ratioInf 4 4-ratioInf 4 5) < 1/8 := by
  rw [original (show 4 ≤ 4 from le_rfl),original (by decide : 4 ≤ 5)]
  exact Quart.initial (Quart.checked 0 le_rfl (by decide))

theorem four_decreasing {T : ℕ} (h : 4 ≤ T) : ratioInf 4 (T+1) < ratioInf 4 T :=
  sub_pos.mp ((Rebate.positive h).trans (four_choice h))

theorem four_requested {T : ℕ} (h : 4 ≤ T) :
    requested 4 T < ratioInf 4 T-ratioInf 4 (T+1) :=
  (Rebate.stronger h).trans_lt (four_choice h)

theorem four_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] {T : ℕ} (h : 4 ≤ T) :
    1/(50*T*(T-3:ℝ)) < seededValue ν 4 T - seededValue ν 4 (T+1) := by
  rw [seeded_original,seeded_original]
  exact four_choice h

theorem four_limit :
    let b := ⨅ i : ℕ, ratioInf 4 (4+i)
    StrictAnti (fun i : ℕ => ratioInf 4 (4+i)) ∧
    Tendsto (ratioInf 4) atTop (𝓝 b) ∧
    ∀ T : ℕ, 4 ≤ T → b + (1/(150*((T:ℝ)-3)) + 1/(150*((T:ℝ)-2)) + 1/(150*((T:ℝ)-1))) < ratioInf 4 T := by
  obtain ⟨s,e,u⟩ := Rebate.long_run Moment.Jet.checked Quart.checked Rebate.complete
  have eq (i : ℕ) := original (show 4 ≤ 4+i by omega)
  have g : (⨅ i : ℕ, ratioInf 4 (4+i)) = beta 4 := by simp only [beta,eq]
  have v : val 4 =ᶠ[atTop] ratioInf 4 :=
    (eventually_ge_atTop 4).mono fun _ h => (original h).symm
  dsimp only
  rw [g]
  refine ⟨?_,e.congr' v,?_⟩
  · simpa only [eq] using s
  · intro T h
    rw [original h]
    exact u T h

end
end Prophet58.IID
