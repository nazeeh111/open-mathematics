import Direct.RepeatUnateFaces

/-!
# Conditional losses from the same labeled sample

At a leaf the observed mass of positive labels is multiplied by the
inverse face probability and clipped. A true label costs its complement.
Averaging the two child scores propagates the same error bound through
the tree. The estimate holds simultaneously for all fresh trees of the
allowed depth, so comparison on the training data costs two such errors.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Unate
open Cut

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
  {Q : J → Input I} {label : J → Bool} {f : Input I → Bool}
  {D : ℕ} {η : ℚ} {F : Face I} {t : DT I}

/-- The numerator counts the positive examples fitting the face.
All examples, including repeated words, count in the denominator. -/
def labelMass (Q : J → Input I) (label : J → Bool) (F : Face I) : ℚ :=
  ((univ.filter fun j => Fits F (Q j) ∧ label j = true).card : ℚ) / Fintype.card J

def GoodLabels (f : Input I → Bool) (Q : J → Input I) (label : J → Bool) (D : ℕ) (η : ℚ) : Prop :=
  ∀ F : Face I, Prune.width F ≤ D → |labelMass Q label F - labelMass id f F| ≤ η

/-- This uses no empirical conditional denominator, including on a face
that the sample misses. -/
def leafScore (Q : J → Input I) (label : J → Bool) (F : Face I) (b : Bool) : ℚ :=
  let p := clip (2^Prune.width F * labelMass Q label F)
  if b then 1 - p else p

def score (Q : J → Input I) (label : J → Bool) : Face I → DT I → ℚ
  | F, .leaf b => leafScore Q label F b
  | F, .ask i l r =>
    (score Q label (pin F i false) l + score Q label (pin F i true) r) / 2

theorem false_error (f : Input I → Bool) (F : Face I) :
    Prune.error f F (.leaf false) = 2^Prune.width F * labelMass id f F := by
  have eq : Prune.restrictedAvg F (fun x => Prune.disagree (f x) false) = labelMass id f F := by
    rw [Prune.restrictedAvg, Prune.avg, labelMass, ← sum_boole]
    simp only [Prune.disagree, Bool.not_eq_false, id_eq, ite_and]
  rw [← eq, ← Prune.avg_write]
  rfl

theorem true_error (f : Input I → Bool) (F : Face I) :
    Prune.error f F (.leaf true) = 1 - 2^Prune.width F * labelMass id f F := by
  rw [← false_error]
  have both : Prune.error f F (.leaf true) + Prune.error f F (.leaf false) = 1 := by
    change Prune.avg (fun x => Prune.disagree (Prune.rest f F x) true) +
      Prune.avg (fun x => Prune.disagree (Prune.rest f F x) false) = 1
    have pair (b : Bool) : Prune.disagree b true + Prune.disagree b false = 1 := by
      cases b <;> norm_num [Prune.disagree]
    rw [Prune.avg, Prune.avg, ← add_div, ← sum_add_distrib]
    simp only [pair, sum_const, nsmul_eq_mul, card_univ, mul_one,
      div_self (Prune.volume_pos I).ne']
  exact eq_sub_of_add_eq both

/-- Estimating a single positive mass suffices for either prediction. -/
theorem GoodLabels.leaf (good : GoodLabels f Q label D η)
    (short : Prune.width F ≤ D) (b : Bool) :
    |leafScore Q label F b - Prune.error f F (.leaf b)| ≤ 2^D * η := by
  have lo : 0 ≤ labelMass id f F := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hi : 2^Prune.width F * labelMass id f F ≤ 1 := by
    rw [← false_error]
    exact Prune.dist_le_one _ _
  have close := conditional_close short lo hi (good F short)
  cases b
  · rw [false_error]
    exact close
  rw [true_error, leafScore]
  simp only [if_true, sub_sub_sub_cancel_left, abs_sub_comm]
  exact close

/-- No union bound over candidate trees is necessary. -/
theorem GoodLabels.tree (good : GoodLabels f Q label D η) (fr : Fresh t F)
    (short : Prune.width F + depth t ≤ D) :
    |score Q label F t - Prune.error f F t| ≤ 2^D * η := by
  induction t generalizing F with
  | leaf b =>
    rw [score]
    exact good.leaf (by simpa [depth] using short) b
  | ask i l r il ir =>
    rw [Fresh] at fr
    rw [depth] at short
    have low := abs_le.mp (il fr.2.1 (by rw [Prune.width_pin fr.1]; omega))
    have high := abs_le.mp (ir fr.2.2 (by rw [Prune.width_pin fr.1]; omega))
    have avg := Prune.error_ask f fr.1 l r
    rw [score, abs_le]
    constructor
    · linarith only [avg, low.1, high.1]
    linarith only [avg, low.2, high.2]

theorem GoodLabels.root (good : GoodLabels f Q label D η) (fr : Fresh t blank)
    (short : depth t ≤ D) :
    |score Q label blank t - Prune.dist f t.run| ≤ 2^D * η := by
  exact good.tree fr (by simpa only [Prune.width_blank, zero_add] using short)

/-- Any data-dependent choice beating the witness on estimated loss
also beats its true loss up to the two estimation errors. -/
theorem GoodLabels.compare {o : DT I} (good : GoodLabels f Q label D η)
    (fr : Fresh t blank) (short : depth t ≤ D) (fo : Fresh o blank) (small : depth o ≤ D)
    (best : score Q label blank o ≤ score Q label blank t) :
    Prune.dist f o.run ≤ Prune.dist f t.run + 2^(D+1) * η := by
  rw [pow_succ]
  linarith only [best, (abs_le.mp (good.root fr short)).2, (abs_le.mp (good.root fo small)).1]

end Direct.Repetition.Unate
