import Direct.RepeatOptimizeLevels

/-!
# Selecting the tree from labeled examples

The computed root entry minimizes the exact empirical objective for
every sample. The two accuracy events then imply the uniform error bound
for this particular output. The dictionary bound also limits the number
of entries filled by the recurrence. No assumption about a supplied
minimizer is used.
-/

open Finset UniformBarrier
namespace Direct.Repetition.Optimize
open Cut

variable {I J : Type} [Fintype I] [Fintype J] {s r D m L : ℕ} {ε : ℚ} {t : DT I}

section
variable [DecidableEq I]

/-- Any complete order of scanning the coordinates works. On accurate
data the optimizer meets the depth, size and error guarantees. -/
theorem result_guarantee (P : Problem I J) (u : Unate.IsUnate t.run) (fr : Fresh t blank)
    (size : t.leaves ≤ s) (read : ∀ i, occurs i t ≤ r)
    (pos : 1 ≤ s) (eps : 0 < ε) (unit : ε ≤ 1) (scale : 16*s ≤ ε * 2^P.D)
    (popular : P.m < P.D → 64*r*P.D ≤ ε * 2^P.m)
    (length : 128 * (P.D:ℚ)^2 ≤ ε * 2^L) (rate : P.rate = Unate.tau P.D ε)
    (moments : Unate.GoodMoments t.run P.words P.labels P.D (Unate.eta P.D))
    (labels : Unate.GoodLabels t.run P.words P.labels P.D (Unate.eta P.D)) :
    let U := Ledger.dictionary (Allowed P)
    let o := (result P s).tree
    U.card ≤ 1 + 2 * (Fintype.card I)^2 *
      2^(27*P.D + Ledger.outside P.D P.m + 1 + 2 * Ledger.outside P.D P.m * L) ∧
    Unate.Within U blank o ∧ Fresh o blank ∧ depth o ≤ P.D ∧ o.leaves ≤ s ∧
      ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) < ε := by
  obtain ⟨bound, _, sound⟩ :=
    Unate.sample_guarantee u fr size read pos eps unit scale popular length moments labels
  obtain ⟨out, best⟩ := result_spec P pos
  rw [rate] at out best
  refine ⟨?_, ?_⟩
  · simpa only [Allowed, rate] using bound
  simpa only [Allowed, rate] using sound _ out best

/-- The signed moment event alone controls the number of table entries.
No hypothesis on label frequencies or on the read bound is needed here. -/
theorem table_bound (P : Problem I J) (u : Unate.IsUnate t.run)
    (size : t.leaves ≤ s) (pos : 1 ≤ s) (unit : ε ≤ 1) (scale : 16*s ≤ ε * 2^P.D)
    (length : 128 * (P.D:ℚ)^2 ≤ ε * 2^L) (rate : P.rate = Unate.tau P.D ε)
    (moments : Unate.GoodMoments t.run P.words P.labels P.D (Unate.eta P.D)) :
    (∑ n ∈ range (P.D+1), (table P s (P.D-n) (frontier P n)).length) ≤
      (1 + 2 * (Fintype.card I)^2 *
        2^(27*P.D + Ledger.outside P.D P.m + 1 + 2 * Ledger.outside P.D P.m * L)) * s := by
  rw [cell_count]
  apply Nat.mul_le_mul_right
  rw [Allowed, rate]
  exact Ledger.signed_cap t P.m size pos unit scale length u moments

end

variable [LinearOrder I]

/-- Executable choice for ordered coordinates, for example I = Fin n.
Neither the hidden tree nor the signs of its influences are inputs. -/
def learn (Q : J → Input I) (label : J → Bool) (s D m : ℕ) (ε : ℚ) : DT I :=
  (result (problem Q label D m (Unate.tau D ε)) s).tree

theorem learn_spec (Q : J → Input I) (label : J → Bool) (D m : ℕ) (ε : ℚ) (pos : 1 ≤ s) :
    let o := learn Q label s D m ε
    Unate.Candidate (Unate.empirical Q label) s D m (Unate.tau D ε) o ∧
    ∀ v, Unate.Candidate (Unate.empirical Q label) s D m (Unate.tau D ε) v →
      Unate.score Q label blank o ≤ Unate.score Q label blank v :=
  result_spec (problem Q label D m (Unate.tau D ε)) pos

/-- Apply the sample guarantee to the tree the learner actually returns. -/
theorem learn_accuracy {Q : J → Input I} {label : J → Bool}
    (u : Unate.IsUnate t.run) (fr : Fresh t blank) (size : t.leaves ≤ s)
    (read : ∀ i, occurs i t ≤ r) (pos : 1 ≤ s) (eps : 0 < ε) (unit : ε ≤ 1)
    (scale : 16*s ≤ ε * 2^D) (popular : m < D → 64*r*D ≤ ε * 2^m)
    (length : 128 * (D:ℚ)^2 ≤ ε * 2^L)
    (moments : Unate.GoodMoments t.run Q label D (Unate.eta D))
    (labels : Unate.GoodLabels t.run Q label D (Unate.eta D)) :
    let U := Ledger.dictionary (Unate.Available (Unate.empirical Q label) D m (Unate.tau D ε))
    let o := learn Q label s D m ε
    U.card ≤ 1 + 2 * (Fintype.card I)^2 *
      2^(27*D + Ledger.outside D m + 1 + 2 * Ledger.outside D m * L) ∧
    Unate.Within U blank o ∧ Fresh o blank ∧ depth o ≤ D ∧ o.leaves ≤ s ∧
      ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) < ε :=
  result_guarantee (problem Q label D m (Unate.tau D ε)) u fr size read pos eps unit scale
    popular length rfl moments labels

end Direct.Repetition.Optimize
