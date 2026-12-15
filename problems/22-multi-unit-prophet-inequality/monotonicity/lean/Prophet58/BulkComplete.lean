import Prophet58.BulkGaussian
import Prophet58.BulkRational
import Prophet58.BulkMargin
import Prophet58.BulkLimit
import Prophet58.Seed

/-! The quantitative comparison in the original experiment in
the range k (T+1-k) ≥ 10^8 (T+1). -/
namespace Prophet58
noncomputable section
open Real Filter Topology
namespace Bulk

variable {k T : ℕ}

/-- Both budgets must be large. The ratio of the two is unrestricted. -/
def large (k T : ℕ) := 10^8*((T:ℝ)+1) ≤ k*((T:ℝ)+1-k)

theorem monotone (h : large k T) {n : ℕ} (hn : T ≤ n) : large k n := by
  have q : (10:ℝ)^8 ≤ k := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (T:ℝ)+1)
    unfold large at h
    linarith only [h,sq_nonneg (k:ℝ)]
  have v := mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr
    (Nat.cast_le.mpr hn : (T:ℝ) ≤ n))
  unfold large at h ⊢
  linarith only [v,h]

theorem budgets (hk : 0 < k) (hn : k ≤ T) (h : large k T) :
    ∃ i j : ℕ, k=i+1 ∧ T=i+j+2 ∧ 10000 ≤ Prophet58.scale i j := by
  have t : k < T := by
    apply lt_of_le_of_ne hn
    intro e
    subst T
    unfold large at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨i,hi⟩ : ∃ i, k=i+1 := ⟨k-1, by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, T=i+j+2 := ⟨T-k-1,by omega⟩
  refine ⟨i,j,hi,hj,?_⟩
  rw [hi,hj] at h
  unfold large at h
  unfold Prophet58.scale
  refine le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity)]
  push_cast at h
  linarith only [h]

theorem stated (hk : 0 < k) (hn : k ≤ T) (h : large k T) :
    5*requested k T < val k T - val k (T+1) := by
  obtain ⟨i,j,rfl,rfl,u⟩ := budgets hk hn h
  exact compare Normal.profile u

end Bulk

namespace IID
variable {k T : ℕ}

theorem bulk_explicit (hk : 0 < k) (hn : k ≤ T) (h : Bulk.large k T) :
    (71/10000*√(k*((T:ℝ)+1-k)/((T:ℝ)+1))-73/5) / (((T:ℝ)+1-k)*T) <
      ratioInf k T - ratioInf k (T+1) := by
  rw [original hn,original (hn.trans (Nat.le_succ T))]
  obtain ⟨i,j,rfl,rfl,u⟩ := Bulk.budgets hk hn h
  push_cast
  rw [show (i:ℝ)+j+2+1-(i+1)=j+2 by ring,
    show (i:ℝ)+j+2+1=i+j+3 by ring]
  exact Bulk.explicit Bulk.Normal.profile u

theorem bulk_gap (hk : 0 < k) (hn : k ≤ T) (h : Bulk.large k T) :
    5*requested k T < ratioInf k T - ratioInf k (T+1) := by
  rw [original hn,original (hn.trans (Nat.le_succ T))]
  exact Bulk.stated hk hn h

theorem bulk_rational (hk : 0 < k) (hn : k ≤ T) (h : Bulk.large k T) :
    5*requested k T < ratioInf k T - ratioInf k (T+1) := by
  rw [original hn,original (hn.trans (Nat.le_succ T))]
  obtain ⟨i,j,rfl,rfl,u⟩ := Bulk.budgets hk hn h
  exact Bulk.compare Bulk.rational_profile u

theorem bulk_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hk : 0 < k) (hn : k ≤ T)
    (h : Bulk.large k T) :
    5*requested k T < seededValue ν k T - seededValue ν k (T+1) := by
  rw [seeded_original,seeded_original]
  exact bulk_gap hk hn h

theorem bulk_decreasing (hk : 0 < k) (hn : k ≤ T) (h : Bulk.large k T) :
    ratioInf k (T+1) < ratioInf k T := by
  have q := requested_pos hk hn
  exact sub_pos.mp ((by positivity : 0 < 5*requested k T).trans (bulk_gap hk hn h))

theorem bulk_limit (hk : 0 < k) (hn : k ≤ T) (h : Bulk.large k T) :
    let L := ⨅ i : ℕ, ratioInf k (T+i)
    StrictAnti (fun i : ℕ => ratioInf k (T+i)) ∧
    Tendsto (ratioInf k) atTop (𝓝 L) ∧
    L + Bulk.bonus k T < ratioInf k T := by
  obtain ⟨s,e,u⟩ := Bulk.improved hk hn
    (fun j hj => Bulk.stated hk (hn.trans hj) (Bulk.monotone h hj))
  have eq (i : ℕ) := original (hn.trans (Nat.le_add_right T i))
  have v : val k =ᶠ[atTop] ratioInf k :=
    (eventually_ge_atTop k).mono fun _ hj => (original hj).symm
  dsimp only
  rw [original hn]
  simp only [eq]
  exact ⟨s,e.congr' v,u⟩

end IID
end
end Prophet58
