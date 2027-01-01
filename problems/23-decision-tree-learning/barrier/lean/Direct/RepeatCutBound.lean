import Direct.RepeatCutScore

/-!
# Hidden batch bounds

The most local estimate uses the weighted sum of reachable stopping
counts on the present face. A common upper bound q works in particular
for pivotal pairs. The read-r estimate needs only a bound on the size
of the intersection of the two rows.
-/

open Finset Direct.Repetition.Filter
namespace Direct.Repetition.Cut

variable {I R K : Type} [DecidableEq I] {F : Face I} {t : DT I}
  {G : Rows I R} {S : Finset R} {q r L : ℕ}

theorem ways_read (cap : ∀ j, occurs j t ≤ r)
    (short : ∀ p ∈ S, (G p true ∩ G p false).card ≤ L) :
    ∀ p ∈ S, ways t (G p true) (G p false) ≤ r * L :=
  fun p m => (read_bound cap _ _).trans (Nat.mul_le_mul_left r (short p m))

theorem ways_pivotal (cap : ∀ j, occurs j t ≤ r)
    (single : ∀ p ∈ S, ∃ j, G p true ∩ G p false = {j}) :
    ∀ p ∈ S, ways t (G p true) (G p false) ≤ r := by
  intro p m
  obtain ⟨j,e⟩ := single p m
  simpa [e] using read_bound cap (G p true) (G p false)

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem weighted_local (w : R → K) (hw : ∀ p ∈ S, 0 ≤ w p)
    (a : Compatible G S F) (ok : Correct G S t F) (d : ℕ) :
    score G w S (hidden t F d) ≤
      (∑ p ∈ S, w p * (localWays t F (G p true) (G p false) : K)) / 2^d := by
  rw [hidden_score w a ok]
  apply div_le_div_of_nonneg_right _ (pow_nonneg zero_le_two _)
  exact sum_le_sum fun p m => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (count_le (ok p m) d)) (hw p m)

theorem weighted_ways (w : R → K) (hw : ∀ p ∈ S, 0 ≤ w p)
    (a : Compatible G S F) (ok : Correct G S t F)
    (cap : ∀ p ∈ S, ways t (G p true) (G p false) ≤ q) (d : ℕ) :
    score G w S (hidden t F d) ≤ (∑ p ∈ S, w p) * q / 2^d := by
  refine (weighted_local w hw a ok d).trans ?_
  apply div_le_div_of_nonneg_right _ (pow_nonneg zero_le_two _)
  rw [sum_mul]
  exact sum_le_sum fun p m => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((localWays_le _ _ _ _).trans (cap p m))) (hw p m)

/-- The same hidden batch works for every pair on the list. -/
theorem score_ways (a : Compatible G S F) (ok : Correct G S t F)
    (cap : ∀ p ∈ S, ways t (G p true) (G p false) ≤ q) (d : ℕ) :
    score G (fun _ => (1 : K)) S (hidden t F d) ≤ (S.card : K) * q / 2^d := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    weighted_ways (fun _ => (1 : K)) (fun _ _ => zero_le_one) a ok cap d

/-- For example L may bound the positive row lengths. -/
theorem score_read (a : Compatible G S F) (ok : Correct G S t F)
    (cap : ∀ j, occurs j t ≤ r)
    (short : ∀ p ∈ S, (G p true ∩ G p false).card ≤ L) (d : ℕ) :
    score G (fun _ => (1 : K)) S (hidden t F d) ≤ (S.card : K) * r * L / 2^d := by
  rw [mul_assoc,← Nat.cast_mul]
  exact score_ways a ok (ways_read cap short) d

end Direct.Repetition.Cut
