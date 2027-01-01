import Direct.RepeatContracts

/-!
# Comparison of list costs and bounds at the ends of a chain

On each retention slice, transport the mass along balanced edges. The
balanced load stays constant on an edge, while a decreasing comparison
array can only increase. This bounds the weighted sum of ratios, and
the logarithm inequality then compares costs for arrays of equal mass.

For an initial upper bound, take the retained set from the entire ground
set and independently choose a uniform subset as the destination. The
price is then constant. At the other end, a total mass at most one forces
every load to be at most one, making every price nonnegative.
-/

open Finset Real
noncomputable section
namespace Direct.Repetition.Lists

variable (I : Type) [DecidableEq I] [Fintype I]

namespace Cross

/-- The numerator can be any nonnegative decreasing function on a slice. -/
theorem slice_ratio (sl : Slices I) (w : Finset I → ℝ) (hw : ∀ s, 0 ≤ w s)
    (y : Finset I) (q : Finset I → ℝ) (hq : ∀ u, 0 ≤ q u) (hm : Antitone q) :
    (∑ s, w s * keep s y * (q s / load w y s)) ≤ ∑ u, q u := by
  obtain ⟨f, hf, he⟩ := sl.balanced w hw y
  rw [← he]
  let r (u : Finset I) := q u / Flow.marginal f u
  have hedge (s u : Finset I) (hp : 0 < f s u) : r s ≤ r u := by
    unfold r
    rw [hf.level hp]
    exact div_le_div_of_nonneg_right (hm (hf.down hp)) (hf.toTransport.marginal_nonneg s)
  refine (hf.toTransport.le_weighted r r hedge).trans (sum_le_sum fun u _ => ?_)
  unfold r
  rcases (hf.toTransport.marginal_nonneg u).eq_or_lt with h0 | hp
  · rw [← h0, zero_mul]
    exact hq u
  · rw [mul_div_cancel₀ _ hp.ne']

/-- The cost difference on a slice is at most the mass difference.
Only positive source terms require taking logs of a quotient. -/
theorem slice_delta (laws : Laws I) (sl : Slices I) (w : Finset I → ℝ)
    (hw : ∀ s, 0 ≤ w s) (y : Finset I) (q : Finset I → ℝ)
    (hq : ∀ u, 0 ≤ q u) (hm : Antitone q) (hp : ∀ s, 0 < w s → y ⊆ s → 0 < q s) :
    (∑ s, w s * keep s y * (log (q s) - log (load w y s))) ≤
      (∑ u, q u) - ∑ s, w s * keep s y := by
  refine le_trans ?_ (sub_le_sub (slice_ratio I sl w hw y q hq hm) le_rfl)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  rcases (hw s).eq_or_lt with h0 | hs
  · simp only [← h0, zero_mul, sub_self, le_refl]
  rcases (laws.keep_nonneg s y).eq_or_lt with h0 | hy
  · simp only [← h0, mul_zero, zero_mul, sub_self, le_refl]
  have hys := (laws.keep_pos s y).mp hy
  have hqpos := hp s hs hys
  have hload := sl.pos w hw s hs y s hys Subset.rfl
  rw [← log_div hqpos.ne' hload.ne']
  calc
    _ ≤ w s * keep s y * (q s / load w y s - 1) :=
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hqpos hload)) (mul_pos hs hy).le
    _ = _ := by rw [mul_sub, mul_one]

end Cross

theorem compare_cost (laws : Laws I) (sl : Slices I) : CompareBound I := by
  intro w hw q hq hm hp htot
  rw [← sub_nonpos]
  calc
    _ = ∑ y, ∑ s, w s * keep s y * (log (q y s) - log (load w y s)) := by
      rw [sum_comm, cost, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sub, price, price, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    _ ≤ ∑ y, ((∑ u, q y u) - ∑ s, w s * keep s y) :=
      sum_le_sum fun y _ => Cross.slice_delta I laws sl w hw y (q y) (hq y) (hm y)
        (fun s hs => hp s hs y)
    _ = 0 := by
      rw [sum_sub_distrib, htot, sum_comm]
      simp only [← mul_sum, laws.keep_sum, mul_one, sub_self]

namespace Cross

/-- A reference array with uniform destinations, independent of retention. -/
def reference (M : ℝ) (y u : Finset I) : ℝ :=
  M * keep univ y * fair univ u

theorem reference_pos (laws : Laws I) (M : ℝ) (hM : 0 < M) (y u : Finset I) :
    0 < reference I M y u :=
  mul_pos (mul_pos hM ((laws.keep_pos univ y).mpr (subset_univ y)))
    ((laws.fair_pos univ u).mpr (subset_univ u))

/-- The factor of three in the bit count comes from the denominator
of the retention probability and the uniform choice of destination. -/
theorem constant_term (laws : Laws I) (M : ℝ) (hM : 0 < M) (y s : Finset I) :
    (y.card : ℝ) * log 3 - log (reference I M y s) =
      3 * (Fintype.card I : ℝ) * log 2 - log M := by
  have hk := (laws.keep_pos univ y).mpr (subset_univ y)
  have hf := (laws.fair_pos univ s).mpr (subset_univ s)
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  rw [reference, log_mul (mul_pos hM hk).ne' hf.ne', log_mul hM.ne' hk.ne']
  simp only [keep, fair, subset_univ, if_true, card_univ]
  rw [log_div (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
    log_div one_ne_zero (pow_ne_zero _ (by norm_num)), log_one, log_pow, log_pow, log_pow, h4]
  ring

theorem reference_price (laws : Laws I) (M : ℝ) (hM : 0 < M) (s : Finset I) :
    price (reference I M) s = 3 * (Fintype.card I : ℝ) * log 2 - log M := by
  simp only [price, constant_term I laws M hM, ← sum_mul, laws.keep_sum, one_mul]

end Cross

theorem end_costs (laws : Laws I) (sl : Slices I) (comp : CompareBound I) :
    EndBounds I := by
  constructor
  · intro w hw hmass
    refine sum_nonneg fun s _ => mul_nonneg (hw s) (sum_nonneg fun y _ => ?_)
    refine mul_nonneg (laws.keep_nonneg s y) (sub_nonneg.mpr ?_)
    have hle : load w y s ≤ 1 := by
      calc
        _ ≤ ∑ u, load w y u := single_le_sum (fun u _ => sl.nonneg w hw y u) (mem_univ s)
        _ ≤ ∑ z, ∑ u, load w z u :=
          single_le_sum (fun z _ => sum_nonneg fun u _ => sl.nonneg w hw z u) (mem_univ y)
        _ = ∑ u, w u := sl.total w hw
        _ ≤ 1 := hmass
    exact (log_nonpos (sl.nonneg w hw y s) hle).trans
      (mul_nonneg (Nat.cast_nonneg y.card) (log_nonneg (by norm_num)))
  · intro w hw M hM hmass
    have hp := Cross.reference_pos I laws M hM
    have hm (y : Finset I) : Antitone (Cross.reference I M y) := by
      intro u v _
      simp [Cross.reference, fair]
    have htot : (∑ y, ∑ u, Cross.reference I M y u) = ∑ s, w s := by
      simp only [Cross.reference, ← mul_sum, laws.fair_sum, mul_one, laws.keep_sum, hmass]
    refine (comp w hw (Cross.reference I M) (fun y u => (hp y u).le) hm
      (fun s _ y _ => hp y s) htot).trans ?_
    simp only [Cross.reference_price I laws M hM, ← sum_mul, hmass, le_refl]

end Direct.Repetition.Lists
