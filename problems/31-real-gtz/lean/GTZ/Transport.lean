import GTZ.Reindex

/-! Changing the labels by a distance-preserving permutation. -/
noncomputable section
namespace GTZ

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem entry_opp : ∀ i j, entry i j = -1 ↔ j = opp i := by decide +kernel
theorem incidence : ∀ i j, occurs i j = if entry i j = -25 then 1 else 0 := by decide +kernel

theorem perm_near {e : Equiv.Perm Index} (hc : ∀ i j, entry (e i) (e j) = entry i j)
    {v w : Vector20} (h : ∀ i, w i = v (e i)) (i : Index) :
    nearSum w i = nearSum v (e i) :=
  calc
    _ = ∑ j, (occurs i j : ℝ) * w j := (count_sum w i).symm
    _ = ∑ j, (occurs (e i) (e j) : ℝ) * v (e j) :=
      Finset.sum_congr rfl fun j _ => by rw [incidence, incidence, hc, h]
    _ = ∑ j, (occurs (e i) j : ℝ) * v j :=
      Equiv.sum_comp e (fun j => (occurs (e i) j : ℝ) * v j)
    _ = _ := count_sum v _

theorem perm_filters {e : Equiv.Perm Index} (hc : ∀ i j, entry (e i) (e j) = entry i j)
    {v w : Vector20} (h : ∀ i, w i = v (e i)) (hv : Filters v) : Filters w :=
  fun i =>
    have he : e (opp i) = opp (e i) :=
      (entry_opp _ _).mp ((hc i _).trans ((entry_opp i _).mpr rfl))
    by simpa only [h, perm_near hc h, he] using hv (e i)

end GTZ
