import Direct.RepeatContracts

/-!
# Dropping free coordinates

Evaluate both histograms at the original balanced loads. For each index,
restore one coordinate at a time. The slice bound controls the change in
log load when the restored coordinate is retained.
-/

open Finset Real
noncomputable section
namespace Direct.Repetition.Lists

variable (I : Type) [DecidableEq I] [Fintype I]

namespace ShrinkProof

variable {A : Type}

omit [Fintype I] in
theorem hist_nonneg (U : Finset A) (S : A → Finset I) (s : Finset I) :
    0 ≤ hist U S s := by
  unfold hist
  refine sum_nonneg fun a _ => ?_
  split <;> norm_num

omit [Fintype I] in
theorem hist_pos (U : Finset A) (S : A → Finset I) (s : Finset I) :
    0 < hist U S s ↔ ∃ a ∈ U, S a = s := by
  constructor
  · intro h
    by_contra! hn
    have hz : hist U S s = 0 := sum_eq_zero fun a ha => if_neg (hn a ha)
    exact h.ne' hz
  · rintro ⟨a, ha, rfl⟩
    unfold hist
    exact sum_pos' (fun _ _ => by split <;> norm_num) ⟨a, ha, by simp⟩

/-- Sum over the original indices, counting repeated sets with multiplicity. -/
theorem hist_sum (U : Finset A) (S : A → Finset I) (f : Finset I → ℝ) :
    (∑ s, hist U S s * f s) = ∑ a ∈ U, f (S a) := by
  simp only [hist, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp [ite_mul]

/-- The expected value increases if adding a coordinate increases the payoff
both when the coordinate is retained and when it is discarded. -/
theorem keep_mono (laws : Laws I) (P : Finset I → Finset I → ℝ)
    (s t : Finset I) (hst : s ⊆ t)
    (step : ∀ u : Finset I, ∀ i : I, i ∉ u → insert i u ⊆ t →
      ∀ y, y ⊆ u → P u y ≤ P (insert i u) y ∧ P u y ≤ P (insert i u) (insert i y)) :
    (∑ y, keep s y * P s y) ≤ ∑ y, keep t y * P t y := by
  let E (u : Finset I) := ∑ y, keep u y * P u y
  have mono (u : Finset I) (g : Finset I → ℝ) (hg : ∀ y, y ⊆ u → P u y ≤ g y) :
      E u ≤ ∑ y, keep u y * g y := by
    refine sum_le_sum fun y _ => ?_
    by_cases hy : y ⊆ u
    · exact mul_le_mul_of_nonneg_left (hg y hy) (laws.keep_nonneg u y)
    · simp [keep, hy]
  have add (u : Finset I) (i : I) (hi : i ∉ u) (hu : insert i u ⊆ t) :
      E u ≤ E (insert i u) := by
    unfold E
    rw [laws.keep_insert _ _ hi]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ = E u + 3 * E u := by unfold E; ring
      _ ≤ _ := add_le_add (mono u _ fun y hy => (step u i hi hu y hy).1)
        (mul_le_mul_of_nonneg_left (mono u _ fun y hy => (step u i hi hu y hy).2) (by norm_num))
  have grow (d : Finset I) (hd : d ∪ s ⊆ t) : E s ≤ E (d ∪ s) := by
    induction d using Finset.induction_on with
    | empty => simp
    | @insert i d _ ih =>
      rw [insert_union] at hd ⊢
      by_cases hi : i ∈ d ∪ s
      · rw [insert_eq_of_mem hi] at hd ⊢
        exact ih hd
      · exact (ih (insert_subset_iff.mp hd).2).trans (add _ i hi hd)
  simpa only [union_eq_left.mpr hst] using grow t (union_subset Subset.rfl hst)

/-- The old load is positive on the whole interval below a set of positive
mass. Retaining a restored coordinate adds log 3 to the cardinality term,
which covers the possible increase in log load. -/
theorem price_mono (laws : Laws I) (slices : Slices I) (w : Finset I → ℝ)
    (hw : ∀ s, 0 ≤ w s) (s t : Finset I) (ht : 0 < w t) (hst : s ⊆ t) :
    price (load w) s ≤ price (load w) t := by
  unfold price
  apply keep_mono I laws (fun u y => (y.card : ℝ) * log 3 - log (load w y u)) s t hst
  intro u i hi h y hy
  obtain ⟨hit, hut⟩ := insert_subset_iff.mp h
  have hyt := hy.trans hut
  have hyi : i ∉ y := fun hi' => hi (hy hi')
  have py := slices.pos w hw t ht y _ hyt h
  have dec := log_le_log py (slices.decrease w hw y (subset_insert i u))
  constructor
  · exact sub_le_sub_left dec _
  · have pyi := slices.pos w hw t ht _ _ (insert_subset hit hyt) h
    have up := log_le_log pyi (slices.upper w hw y i hyi (insert i u))
    rw [log_mul (by norm_num) py.ne'] at up
    rw [card_insert_of_not_mem hyi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [dec, up]

end ShrinkProof

open ShrinkProof

theorem shrink_law (laws : Laws I) (slices : Slices I) (compare : CompareBound I) :
    ShrinkBound I := by
  intro A U S T hsub
  have hs := hist_nonneg I U S
  have ht := hist_nonneg I U T
  have hpos (s : Finset I) (h : 0 < hist U T s) (y : Finset I) (hy : y ⊆ s) :
      0 < load (hist U S) y s := by
    obtain ⟨a, ha, rfl⟩ := (hist_pos I U T s).mp h
    exact slices.pos _ hs (S a) ((hist_pos I U S _).mpr ⟨a, ha, rfl⟩)
      y (T a) (hy.trans (hsub a ha)) (hsub a ha)
  have mass : (∑ s, hist U S s) = ∑ s, hist U T s := by
    simpa only [mul_one] using (hist_sum I U S (fun _ => 1)).trans
      (hist_sum I U T (fun _ => 1)).symm
  refine (compare _ ht _ (slices.nonneg _ hs) (slices.decrease _ hs) hpos
    ((slices.total _ hs).trans mass)).trans ?_
  unfold cost
  rw [hist_sum, hist_sum]
  exact sum_le_sum fun a ha => price_mono I laws slices _ hs _ _
    ((hist_pos I U S _).mpr ⟨a, ha, rfl⟩) (hsub a ha)

end Direct.Repetition.Lists
