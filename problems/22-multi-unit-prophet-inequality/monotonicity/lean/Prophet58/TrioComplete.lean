import Prophet58.TrioFinish
import Prophet58.TrioData
import Prophet58.StripData

/-! Full proof in the original i.i.d. experiment, including all finite
witness arithmetic. No inputs from the general numerical tables occur. -/

namespace Prophet58.IID
noncomputable section
open Filter Topology

theorem three_choice {T : ℕ} (h : 3 ≤ T) :
    1/(100*T*(T-2:ℝ)) < ratioInf 3 T - ratioInf 3 (T+1) := by
  rw [original h,original (show 3 ≤ T+1 by omega)]
  exact Strip.drop Trio.checked Strip.complete h

theorem three_finite {T : ℕ} (h : 3 ≤ T) (u : T ≤ 214) :
    1/(8*T*(T-2:ℝ)) < ratioInf 3 T - ratioInf 3 (T+1) := by
  rw [original h,original (show 3 ≤ T+1 by omega)]
  exact Trio.compare Trio.checked h u

theorem three_first :
    1/8 < 3*(ratioInf 3 3-ratioInf 3 4) ∧
    3*(ratioInf 3 3-ratioInf 3 4) < 127/1000 := by
  rw [original (show 3 ≤ 3 from le_rfl),original (by decide : 3 ≤ 4)]
  exact Trio.initial (Trio.checked 0 le_rfl (by decide))

theorem three_decreasing {T : ℕ} (h : 3 ≤ T) : ratioInf 3 (T+1) < ratioInf 3 T :=
  sub_pos.mp ((Strip.positive h).trans (three_choice h))

theorem three_requested {T : ℕ} (h : 3 ≤ T) :
    requested 3 T < ratioInf 3 T-ratioInf 3 (T+1) :=
  (Strip.stronger h).trans_lt (three_choice h)

theorem three_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] {T : ℕ} (h : 3 ≤ T) :
    1/(100*T*(T-2:ℝ)) < seededValue ν 3 T - seededValue ν 3 (T+1) := by
  rw [seeded_original,seeded_original]
  exact three_choice h

theorem three_limit :
    let b := ⨅ i : ℕ, ratioInf 3 (3+i)
    StrictAnti (fun i : ℕ => ratioInf 3 (3+i)) ∧
    Tendsto (ratioInf 3) atTop (𝓝 b) ∧
    ∀ T : ℕ, 3 ≤ T → b + (1/(200*(T-2:ℝ)) + 1/(200*(T-1:ℝ))) < ratioInf 3 T := by
  obtain ⟨s,e,u⟩ := Strip.long_run Trio.checked Strip.complete
  have eq (i : ℕ) := original (show 3 ≤ 3+i by omega)
  have g : (⨅ i : ℕ, ratioInf 3 (3+i)) = beta 3 := by simp only [beta,eq]
  have v : val 3 =ᶠ[atTop] ratioInf 3 :=
    (eventually_ge_atTop 3).mono fun _ h => (original h).symm
  dsimp only
  rw [g]
  refine ⟨?_,e.congr' v,?_⟩
  · simpa only [eq] using s
  · intro T h
    rw [original h]
    exact u T h

end
end Prophet58.IID
