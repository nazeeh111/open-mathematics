import Prophet58.PairFinish
import Prophet58.BandData

/-! Full proof in the original i.i.d. experiment, including all finite
witness arithmetic. No inputs from the general numerical tables occur. -/

namespace Prophet58.IID
noncomputable section
open Filter Topology

theorem two_choice {T : ℕ} (h : 2 ≤ T) :
    1/(500*T*(T-1:ℝ)) < ratioInf 2 T - ratioInf 2 (T+1) := by
  rw [original h,original (show 2 ≤ T+1 by omega)]
  exact Pair.drop Band.checked h

theorem two_decreasing {T : ℕ} (h : 2 ≤ T) : ratioInf 2 (T+1) < ratioInf 2 T :=
  sub_pos.mp ((Pair.positive h).trans (two_choice h))

theorem two_requested {T : ℕ} (h : 2 ≤ T) :
    requested 2 T < ratioInf 2 T-ratioInf 2 (T+1) :=
  (Pair.stronger h).trans_lt (two_choice h)

theorem two_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] {T : ℕ} (h : 2 ≤ T) :
    1/(500*T*(T-1:ℝ)) < seededValue ν 2 T - seededValue ν 2 (T+1) := by
  rw [seeded_original,seeded_original]
  exact two_choice h

theorem two_limit :
    let b := ⨅ i : ℕ, ratioInf 2 (2+i)
    StrictAnti (fun i : ℕ => ratioInf 2 (2+i)) ∧
    Tendsto (ratioInf 2) atTop (𝓝 b) ∧
    ∀ T : ℕ, 2 ≤ T → b + 1/(500*(T-1:ℝ)) < ratioInf 2 T := by
  obtain ⟨s,e,u⟩ := Pair.long_run Band.checked
  have eq (i : ℕ) := original (show 2 ≤ 2+i by omega)
  have g : (⨅ i : ℕ, ratioInf 2 (2+i)) = beta 2 := by simp only [beta,eq]
  have v : val 2 =ᶠ[atTop] ratioInf 2 :=
    (eventually_ge_atTop 2).mono fun _ h => (original h).symm
  dsimp only
  rw [g]
  refine ⟨?_,e.congr' v,?_⟩
  · simpa only [eq] using s
  · intro T h
    rw [original h]
    exact u T h

end
end Prophet58.IID
