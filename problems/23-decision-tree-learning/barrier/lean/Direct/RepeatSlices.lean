import Direct.RepeatLaws

/-!
# Balanced loads on the retention slices

Adding a coordinate to the retained set triples the weights of sources
containing it and removes all other sources. Projection bounds thus control
ratios of two loads. To sum the ratios, transport the denominator's mass
along edges on which the denominator is constant and the numerator increases
weakly.
-/

open Finset
noncomputable section
namespace Direct.Repetition.Lists

variable (I : Type) [DecidableEq I] [Fintype I]

namespace SliceProof

theorem balanced (h : Laws I) (w : Finset I → ℝ) (hw : ∀ s, 0 ≤ w s) (y : Finset I) :
    ∃ f, Flow.Balanced (fun s => w s * keep s y) f ∧ Flow.marginal f = load w y := by
  have hs : ∀ s, 0 ≤ w s * keep s y := fun s => mul_nonneg (hw s) (h.keep_nonneg s y)
  refine ⟨_, (Flow.exists_balanced hs).choose_spec, ?_⟩
  unfold load
  rw [dif_pos hs]

theorem nonneg (h : Laws I) (w : Finset I → ℝ) (hw : ∀ s, 0 ≤ w s) (y u : Finset I) :
    0 ≤ load w y u := by
  obtain ⟨f, hf, he⟩ := balanced I h w hw y
  rw [← he]
  exact hf.toTransport.marginal_nonneg u

/-- A positive row uses some edge. Its endpoint has the same load as the
source, so every subset of that source also has positive load. -/
theorem pos (h : Laws I) (w : Finset I → ℝ) (hw : ∀ s, 0 ≤ w s) (s : Finset I)
    (hs : 0 < w s) (y u : Finset I) (hy : y ⊆ s) (hu : u ⊆ s) : 0 < load w y u := by
  obtain ⟨f, hf, he⟩ := balanced I h w hw y
  have hrow : 0 < ∑ v, f s v := by
    rw [hf.row]
    exact mul_pos hs ((h.keep_pos s y).mpr hy)
  have hedge : ∃ v, 0 < f s v := by
    by_contra! hn
    exact not_le_of_gt hrow (sum_nonpos fun v _ => hn v)
  obtain ⟨v, hv⟩ := hedge
  rw [← he]
  calc
    0 < f s v := hv
    _ ≤ Flow.marginal f v := single_le_sum (fun t _ => hf.nonneg t v) (mem_univ s)
    _ = Flow.marginal f s := hf.level hv
    _ ≤ Flow.marginal f u := hf.antitone hu

theorem total (h : Laws I) (w : Finset I → ℝ) (hw : ∀ s, 0 ≤ w s) :
    (∑ y, ∑ u, load w y u) = ∑ s, w s := by
  calc
    _ = ∑ y, ∑ s, w s * keep s y := by
      refine sum_congr rfl fun y _ => ?_
      obtain ⟨f, hf, he⟩ := balanced I h w hw y
      rw [← he]
      exact hf.toTransport.total
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun s _ => by rw [← mul_sum, h.keep_sum, mul_one]

theorem decrease (h : Laws I) (w : Finset I → ℝ) (hw : ∀ s, 0 ≤ w s) (y : Finset I) :
    Antitone (load w y) := by
  obtain ⟨f, hf, he⟩ := balanced I h w hw y
  rw [← he]
  exact hf.antitone

theorem project_bounds (h : Laws I) (w : Finset I → ℝ) (hw : ∀ s, 0 ≤ w s)
    (y : Finset I) (i : I) (hi : i ∉ y) (s : Finset I) :
    3 / 2 * load w y (insert i s) ≤ load w (insert i y) s ∧
      load w (insert i y) s ≤ 3 * load w y (insert i s) := by
  obtain ⟨f, hf, ef⟩ := balanced I h w hw y
  obtain ⟨g, hg, eg⟩ := balanced I h w hw (insert i y)
  have hproj : (fun t => w t * keep t (insert i y)) =
      Flow.project i 3 (fun t => w t * keep t y) := by
    funext t
    by_cases hit : i ∈ t
    · by_cases hyt : y ⊆ t
      · simp only [keep, Flow.project, insert_subset_iff, hit, hyt, and_self, if_true,
          card_insert_of_not_mem hi, pow_succ]
        ring
      · simp [keep, Flow.project, insert_subset_iff, hit, hyt]
    · simp [keep, Flow.project, insert_subset_iff, hit]
  rw [hproj] at hg
  rw [← ef, ← eg]
  exact hf.project_bounds hg (by norm_num) s

theorem upper (h : Laws I) (w : Finset I → ℝ) (hw : ∀ s, 0 ≤ w s)
    (y : Finset I) (i : I) (hi : i ∉ y) (s : Finset I) :
    load w (insert i y) s ≤ 3 * load w y s :=
  (project_bounds I h w hw y i hi s).2.trans
    (mul_le_mul_of_nonneg_left (decrease I h w hw y (subset_insert i s)) (by norm_num))

theorem regular (h : Laws I) (w z : Finset I → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hz : ∀ s, 0 ≤ z s) (s : Finset I) (hws : 0 < w s) (hzs : 0 < z s) :
    Regular s (fun y => load w y s / load z y s) := by
  have pw (y) (hy : y ⊆ s) := pos I h w hw s hws y s hy Subset.rfl
  have pz (y) (hy : y ⊆ s) := pos I h z hz s hzs y s hy Subset.rfl
  refine ⟨fun y hy => div_pos (pw y hy) (pz y hy), ?_⟩
  intro y hy i his hi
  have hlo := (project_bounds I h w hw y i hi s).1
  rw [insert_eq_of_mem his] at hlo
  rw [← mul_div_assoc, div_le_div_iff₀ (pz y hy) (pz _ (insert_subset his hy))]
  calc
    _ ≤ load w y s * (3 * load z y s) :=
      mul_le_mul_of_nonneg_left (upper I h z hz y i hi s) (pw y hy).le
    _ = 2 * (3 / 2 * load w y s) * load z y s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlo zero_le_two) (pz y hy).le

theorem ratio_sum (h : Laws I) (w z : Finset I → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hz : ∀ s, 0 ≤ z s) (y : Finset I) :
    (∑ s, z s * keep s y * (load w y s / load z y s)) ≤ ∑ u, load w y u := by
  obtain ⟨f, hf, he⟩ := balanced I h z hz y
  rw [← he]
  let r (u : Finset I) := load w y u / Flow.marginal f u
  have hedge (s u : Finset I) (hp : 0 < f s u) : r s ≤ r u := by
    unfold r
    rw [hf.level hp]
    exact div_le_div_of_nonneg_right (decrease I h w hw y (hf.down hp))
      (hf.toTransport.marginal_nonneg s)
  refine (hf.toTransport.le_weighted r r hedge).trans (sum_le_sum fun u _ => ?_)
  unfold r
  rcases (hf.toTransport.marginal_nonneg u).eq_or_lt with h0 | hp
  · rw [← h0, zero_mul]
    exact nonneg I h w hw y u
  · rw [mul_div_cancel₀ _ hp.ne']

end SliceProof

theorem slice_laws (h : Laws I) : Slices I :=
  ⟨SliceProof.balanced I h, SliceProof.nonneg I h, SliceProof.pos I h,
    SliceProof.total I h, SliceProof.decrease I h, SliceProof.upper I h,
    SliceProof.regular I h, SliceProof.ratio_sum I h⟩

end Direct.Repetition.Lists
