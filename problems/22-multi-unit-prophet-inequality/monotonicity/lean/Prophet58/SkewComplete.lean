import Prophet58.SkewLimit
import Prophet58.SkewMargin
import Prophet58.MomentData

/-! A quantitative comparison and a summable correction in the
original probability model, for k*(T+1-k) at least 625*(T+1). -/
namespace Prophet58.IID
noncomputable section
open Real Filter Topology

variable {k T : ℕ}

theorem skew_bound (hk : 0 < k) (hn : k ≤ T) (h : Skew.large k T) :
    (59/10000*√(k*((T:ℝ)+1-k)/((T:ℝ)+1))-144/1000) / (((T:ℝ)+1-k)*T) <
      ratioInf k T - ratioInf k (T+1) := by
  rw [original hn,original (hn.trans (Nat.le_succ T))]
  exact Skew.result Moment.Jet.checked hk hn h

theorem skew_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν]
    (hk : 0 < k) (hn : k ≤ T) (h : Skew.large k T) :
    Skew.decrease k T < seededValue ν k T - seededValue ν k (T+1) := by
  rw [seeded_original,seeded_original]
  exact skew_bound hk hn h

theorem skew_decreasing (hk : 0 < k) (hn : k ≤ T) (h : Skew.large k T) :
    ratioInf k (T+1) < ratioInf k T :=
  sub_pos.mp ((Skew.positive hk hn h).trans (skew_bound hk hn h))

theorem skew_limit (hk : 0 < k) (hn : k ≤ T) (h : Skew.large k T) :
    let L := ⨅ i : ℕ, ratioInf k (T+i)
    StrictAnti (fun i : ℕ => ratioInf k (T+i)) ∧
    Tendsto (ratioInf k) atTop (𝓝 L) ∧
    L + Skew.correction k T < ratioInf k T := by
  obtain ⟨s,e,u⟩ := Skew.conclusion hk hn h
    (fun j hj => Skew.result Moment.Jet.checked hk (hn.trans hj) (Skew.persist h hj))
  have eq (i : ℕ) := original (hn.trans (Nat.le_add_right T i))
  have v : val k =ᶠ[atTop] ratioInf k :=
    (eventually_ge_atTop k).mono fun _ hj => (original hj).symm
  dsimp only
  rw [original hn]
  simp only [eq]
  exact ⟨s,e.congr' v,u⟩

end
end Prophet58.IID
