import Prophet58.IID

/-!
Pathwise verification of the prophet. The optimum over arbitrary
subsets of size at most k has layers min(k, number above the height).
Both possible continuations at the first position use the same word.
-/

namespace Prophet58.IID
noncomputable section
open MeasureTheory Set Real

def top : (n k : ℕ) → Word n → ℝ
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | n+1, k+1, w => max (first w + top n k (rest w)) (top n (k+1) (rest w))

def count : (n : ℕ) → Word n → ℝ → ℕ
  | 0, _, _ => 0
  | n+1, w, t => if t < first w then count n (rest w) t + 1 else count n (rest w) t

def curve (n k : ℕ) (w : Word n) (t : ℝ) : ℝ := ↑(min k (count n w t) : ℕ)
def above (x : ℝ) := (Iio x).indicator (fun _ => (1:ℝ))

variable {n k : ℕ}

theorem chosen (w : Word n) (k : ℕ) : Feasible w k (top n k w) := by
  induction n generalizing k with
  | zero => exact .empty _ _
  | succ n ih =>
    cases k with
    | zero => exact .stop _
    | succ k =>
      rw [top]
      rcases le_total (first w + top n k (rest w)) (top n (k+1) (rest w)) with h|h
      · rw [max_eq_right h]
        exact .pass (ih _ _)
      · rw [max_eq_left h]
        exact .take (ih _ _)

theorem Feasible.prophet_bound {w : Word n} {v : ℝ} (h : Feasible w k v) :
    v ≤ top n k w := by
  induction h with
  | empty => exact le_rfl
  | stop => exact le_rfl
  | pass _ ih => exact ih.trans (le_max_right _ _)
  | take _ ih => exact (add_le_add le_rfl ih).trans (le_max_left _ _)

theorem greatest (w : Word n) (k : ℕ) : IsGreatest {v | Feasible w k v} (top n k w) :=
  ⟨chosen w k,fun _ h => Feasible.prophet_bound h⟩

theorem top_meas (n k : ℕ) : Measurable (top n k) := by
  induction n generalizing k with
  | zero => exact measurable_const
  | succ n ih =>
    cases k with
    | zero => exact measurable_const
    | succ k =>
      exact ((first_meas n).add ((ih k).comp (rest_meas n))).max
        ((ih (k+1)).comp (rest_meas n))

theorem top_int (L : Law) (n k : ℕ) : Integrable (top n k) (draws L n) :=
  bounded_int L (top_meas n k) (fun w => chosen w k)

theorem count_anti (w : Word n) : Antitone (count n w) := by
  induction n with
  | zero => exact antitone_const
  | succ n ih =>
    intro x y h
    have he := ih (rest w) h
    rw [count,count]
    by_cases hy : y < first w
    · rw [if_pos hy,if_pos (h.trans_lt hy)]
      omega
    rw [if_neg hy]
    split <;> omega

theorem curve_first (w : Word (n+1)) (k : ℕ) (t : ℝ) :
    curve (n+1) (k+1) w t =
      if t < first w then 1 + curve n k (rest w) t else curve n (k+1) (rest w) t := by
  unfold curve
  rw [count]
  split
  · rw [show min (k+1) (count n (rest w) t+1)=min k (count n (rest w) t)+1 by omega]
    push_cast
    ring
  · rfl

theorem curve_limits (w : Word n) (k : ℕ) (t : ℝ) :
    curve n k w t ≤ curve n (k+1) w t ∧ curve n (k+1) w t ≤ 1+curve n k w t := by
  unfold curve
  constructor
  · exact Nat.cast_le.mpr (show min k (count n w t) ≤ min (k+1) (count n w t) by omega)
  have h : min (k+1) (count n w t) ≤ 1+min k (count n w t) := by omega
  exact_mod_cast h

theorem above_calc (x : ℝ) :
    Integrable (above x) heights ∧ (∫ t, above x t ∂heights) = max x 0 := by
  have e : heights.restrict (Iio x) = volume.restrict (Ioo 0 x) := by
    rw [heights,Measure.restrict_restrict measurableSet_Iio,inter_comm]
    rfl
  constructor
  · apply IntegrableOn.integrable_indicator _ measurableSet_Iio
    rw [IntegrableOn,e]
    exact integrableOn_const.mpr (Or.inr (by rw [volume_Ioo]; exact ENNReal.ofReal_lt_top))
  · rw [above,integral_indicator measurableSet_Iio,e,setIntegral_const,volume_real_Ioo]
    simp

theorem layer_form (w : Word (n+1)) (k : ℕ) :
    curve (n+1) (k+1) w = curve n (k+1) (rest w) ∨
    curve (n+1) (k+1) w = above (first w) + curve n k (rest w) := by
  rcases le_or_gt (count n (rest w) (first w)) k with h|h
  · right
    funext t
    rw [curve_first,Pi.add_apply,above]
    split
    · rename_i u
      rw [indicator_of_mem (mem_Iio.mpr u)]
    · rename_i u
      have b := (count_anti (rest w) (le_of_not_gt u)).trans h
      rw [indicator_of_not_mem (mt mem_Iio.mp u),zero_add]
      unfold curve
      rw [min_eq_right b,min_eq_right (b.trans (Nat.le_succ _))]
  · left
    funext t
    rw [curve_first]
    split
    · rename_i u
      have b := h.trans_le (count_anti (rest w) u.le)
      unfold curve
      rw [min_eq_left b.le,min_eq_left (show k+1 ≤ count n (rest w) t from b)]
      push_cast
      ring
    · rfl

theorem curve_int (w : Word n) (k : ℕ) :
    Integrable (curve n k w) heights ∧ (∫ t, curve n k w t ∂heights) = top n k w := by
  induction n generalizing k with
  | zero =>
    have e : curve 0 k w = fun _ => 0 := by funext x; simp [curve,count]
    rw [e,top]
    simp
  | succ n ih =>
    cases k with
    | zero =>
      have e : curve (n+1) 0 w = fun _ => 0 := by funext x; simp [curve]
      rw [e,top]
      simp
    | succ k =>
      obtain ⟨i,hi⟩ := ih (rest w) k
      obtain ⟨j,hj⟩ := ih (rest w) (k+1)
      obtain ⟨a,ha⟩ := above_calc (first w)
      have h := layer_form w k
      have ci : Integrable (curve (n+1) (k+1) w) heights := by
        rcases h with e|e
        · exact e.symm ▸ j
        · rw [e]; exact a.add i
      have e1 := integral_mono i j (fun t => (curve_limits (rest w) k t).1)
      have e2 := integral_mono j ci (fun t => by
        rw [curve_first]; split
        · exact (curve_limits (rest w) k t).2
        · exact le_rfl)
      have e3 := integral_mono (a.add i) ci (fun t => by
        rw [curve_first,Pi.add_apply,above]; split
        · rename_i u
          rw [indicator_of_mem (mem_Iio.mpr u)]
        · rename_i u
          rw [indicator_of_not_mem (mt mem_Iio.mp u),zero_add]
          exact (curve_limits (rest w) k t).1)
      rw [integral_add' a i,ha,hi] at e3
      rw [hj] at e2
      rw [hi,hj] at e1
      refine ⟨ci,?_⟩
      rw [← max_add_add_right,zero_add] at e3
      rw [top]
      exact le_antisymm (by
        rcases h with e|e
        · rw [e,hj]; exact le_max_right _ _
        · rw [e,integral_add' a i,hi,ha,← max_add_add_right,zero_add]
          exact max_le (le_max_left _ _) (e1.trans (le_max_right _ _)))
        (max_le ((le_max_left _ _).trans e3) e2)

end
end Prophet58.IID
