import Direct.RepeatUnateLoss
import Direct.RepeatPruneRare

/-!
# A witness for empirical comparison

The pruned tree is a candidate under the estimated split tests. On the
two simultaneous accuracy events any candidate minimizing estimated cost
has true uniform error below ε. This is a conditional comparison result.
It assumes the accuracy of the sample and the minimizing property of
the returned tree.
-/

open UniformBarrier
noncomputable section
namespace Direct.Repetition.Unate
open Cut

variable {D m s r : ℕ} {τ η ε : ℚ}

theorem leaf_cap (unit : ε ≤ 1) (scale : 16*s ≤ ε * 2^D) : s ≤ 2^D := by
  apply (Nat.cast_le (α := ℚ)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have up := mul_le_mul_of_nonneg_right unit (pow_nonneg zero_le_two D)
  linarith only [up, scale, Nat.cast_nonneg (α := ℚ) s]

/-- The four terms pay for the cutoff, marked tests, other skips and
the two uses of estimated error. The condition on m is vacuous at m = D. -/
theorem witness_slack (pos : 1 ≤ s) (eps : 0 < ε) (unit : ε ≤ 1)
    (scale : 16*s ≤ ε * 2^D) (popular : m < D → 64*r*D ≤ ε * 2^m) :
    Prune.witnessBound s r m D (tau D ε) + 2^(D+1) * eta D < ε := by
  have h := budget_slack pos unit scale
  have one : 1 ≤ D := by
    by_contra zero
    have a : (1:ℚ) ≤ s := by simpa using (Nat.cast_le (α := ℚ)).mpr pos
    rw [show D = 0 by omega, pow_zero] at scale
    linarith only [a, unit, scale]
  have d : (1:ℚ) ≤ D := by simpa using (Nat.cast_le (α := ℚ)).mpr one
  have first : (s:ℚ) / 2^D ≤ ε / 16 := by
    rw [div_le_iff₀ (pow_pos zero_lt_two _)]
    linarith only [scale]
  have second : Prune.rareBound r m D ≤ ε / 64 := by
    rw [Prune.rareBound]
    split
    · rename_i on
      rw [div_le_iff₀ (pow_pos zero_lt_two _)]
      linarith only [popular on]
    exact div_nonneg eps.le (by norm_num)
  have third : (D:ℚ) * tau D ε = ε / 32 := by
    have den : (0:ℚ) < 32 * D := by linarith only [d]
    rw [tau, ← mul_div_assoc, div_eq_div_iff den.ne' (by norm_num)]
    ring
  have last : (2:ℚ)^(D+1) * eta D ≤ ε / 64 := by
    have rate := mul_le_mul_of_nonneg_right d h.nonneg
    rw [pow_succ]
    linarith only [h.conditional, rate, third]
  unfold Prune.witnessBound
  linarith only [first, second, third, last, eps]

variable {I J : Type} [DecidableEq I] [Fintype I] {t o : DT I}
  {est : Finset I → Input I → I → ℚ}

/-- A fresh tree within both budgets using only admitted splits. -/
structure Candidate (est : Finset I → Input I → I → ℚ) (s D m : ℕ) (τ : ℚ)
    (o : DT I) : Prop where
  fresh : Fresh o blank
  short : depth o ≤ D
  size : o.leaves ≤ s
  supported : Prune.Supported (Available est D m τ) blank o

/-- A single admissible witness satisfies the pruning bound with no
estimation term. Its original read bound need only hold for the target. -/
theorem Accurate.witness (acc : Accurate t.run est D η) (h : Slack D τ η)
    (fr : Fresh t blank) (size : t.leaves ≤ s) (cap : s ≤ 2^D)
    (read : ∀ i, occurs i t ≤ r) (m : ℕ) :
    ∃ v, Candidate est s D m τ v ∧ Prune.dist t.run v.run ≤ Prune.witnessBound s r m D τ := by
  obtain ⟨v, trim, vf, vd, vs, _, error⟩ :=
    Prune.popular_witness fr size cap read h.nonneg m
  refine ⟨v, ⟨vf, vd, vs, trim_supported acc h ?_ trim⟩, error⟩
  intro p A i keep on
  exact le_of_not_gt fun bad => keep ⟨on, bad⟩

variable [Fintype J] {Q : J → Input I} {label : J → Bool}

/-- Only the leaf scores are used to compare the output to the witness.
No assumption of independence between their estimates is needed. -/
theorem comparison_bound (acc : Accurate t.run est D η) (h : Slack D τ η)
    (labels : GoodLabels t.run Q label D η)
    (fr : Fresh t blank) (size : t.leaves ≤ s) (cap : s ≤ 2^D) (read : ∀ i, occurs i t ≤ r)
    (out : Candidate est s D m τ o)
    (best : ∀ v, Candidate est s D m τ v → score Q label blank o ≤ score Q label blank v) :
    Prune.dist t.run o.run ≤ Prune.witnessBound s r m D τ + 2^(D+1) * η := by
  obtain ⟨v, valid, err⟩ := acc.witness h fr size cap read m
  have comparison : Prune.dist t.run o.run ≤ Prune.dist t.run v.run + 2^(D+1) * η :=
    labels.compare valid.fresh valid.short out.fresh out.short (best v valid)
  exact comparison.trans (add_le_add err le_rfl)

/-- Examples-only guarantee conditional on accurate sample means and
minimization over the admitted trees. The split and leaf statistics
depend only on Q and its labels. -/
theorem examples_accuracy (u : IsUnate t.run) (fr : Fresh t blank)
    (size : t.leaves ≤ s) (read : ∀ i, occurs i t ≤ r)
    (pos : 1 ≤ s) (eps : 0 < ε) (unit : ε ≤ 1)
    (scale : 16*s ≤ ε * 2^D) (popular : m < D → 64*r*D ≤ ε * 2^m)
    (moments : GoodMoments t.run Q label D (eta D))
    (labels : GoodLabels t.run Q label D (eta D))
    (out : Candidate (empirical Q label) s D m (tau D ε) o)
    (best : ∀ v, Candidate (empirical Q label) s D m (tau D ε) v →
      score Q label blank o ≤ score Q label blank v) :
    Prune.dist t.run o.run < ε :=
  (comparison_bound (moments.accurate u) (budget_slack pos unit scale) labels fr size
    (leaf_cap unit scale) read out best).trans_lt (witness_slack pos eps unit scale popular)

end Direct.Repetition.Unate
