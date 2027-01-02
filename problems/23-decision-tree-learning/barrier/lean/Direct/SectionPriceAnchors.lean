import Direct.SectionPriceInfluence
import Direct.SectionSpliceActivity
import Direct.SectionSpliceList
import Direct.RepeatCutLabels
import Mathlib.Algebra.BigOperators.Field

/-!
# Selecting enough anchors at bounded cost

An activity threshold `τ` at width `b` forces a changing-edge frequency
at least `τ / 2^(b-1)` for each essential switch coordinate. Estimate each
frequency with error at most one quarter of this value. The squared
influence bound limits the number of selected anchors, and the support
bound limits the list for each of them.
-/

open Finset UniformBarrier Direct.Section.Splice Direct.Repetition.Cut
namespace Direct.Section.Price

variable {I H J : Type} [DecidableEq I] [Fintype I] {f : Event I} {t : DT I}
    {U B : Finset I} {i : I} {b d : ℕ} {τ δ η : ℚ}

theorem squared_density (up : Monotone f) : ∑ i, edgeDensity f i ^ 2 ≤ 1 := by
  simp only [edgeDensity, div_pow, ← sum_div]
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast squared_influence up

theorem count_anchors (up : Monotone f) (pos : 0 ≤ η)
    (dense : ∀ i ∈ U, η ≤ edgeDensity f i) : (U.card : ℚ) * η ^ 2 ≤ 1 := by
  calc
    _ = ∑ _i ∈ U, η ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ U, edgeDensity f i ^ 2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ pos (dense i hi) _
    _ ≤ ∑ i, edgeDensity f i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ U) fun i _ _ => sq_nonneg _
    _ ≤ _ := squared_density up

def threshold (b : ℕ) (τ : ℚ) := τ / 2 ^ (b - 1) / 4

theorem threshold_pos (b : ℕ) (pos : 0 < τ) : 0 < threshold b τ := by
  unfold threshold
  positivity

variable [Fintype H] {V : H → Input I}

def anchors (V : H → Input I) (f : Event I) (b : ℕ) (τ : ℚ) : Finset I :=
  univ.filter fun i => 2 * threshold b τ ≤ Direct.Fit.edge V f blank i

theorem estimate (reg : Direct.Fit.Regular V δ) (shallow : depth t ≤ d)
    (prec : ((2 ^ d : ℕ) : ℚ)^2 * δ ≤ threshold b τ) (i : I) :
    |Direct.Fit.edge V t.run blank i - edgeDensity t.run i| ≤ threshold b τ :=
  (estimate_le reg t
    ((leaves_depth t).trans (Nat.pow_le_pow_right (by decide) shallow)) i).trans prec

theorem anchor_dense (reg : Direct.Fit.Regular V δ) (shallow : depth t ≤ d)
    (prec : ((2 ^ d : ℕ) : ℚ)^2 * δ ≤ threshold b τ)
    (hit : i ∈ anchors V t.run b τ) : threshold b τ ≤ edgeDensity t.run i := by
  have err := (abs_le.mp (estimate reg shallow prec i)).2
  linarith only [err, (mem_filter.mp hit).2]

theorem mem_anchors (reg : Direct.Fit.Regular V δ) (shallow : depth t ≤ d)
    (pos : 0 < τ) (prec : ((2 ^ d : ℕ) : ℚ)^2 * δ ≤ threshold b τ)
    (sw : Switch t.run B) (hi : i ∈ B) (used : Essential t.run i)
    (size : B.card ≤ b) (active : τ ≤ activity t.run B) :
    i ∈ anchors V t.run b τ := by
  have err := (abs_le.mp (estimate reg shallow prec i)).1
  have low := (div_le_iff₀ (by positivity : (0 : ℚ) < 2^(b-1))).mpr
    (active.trans (sw.activity_le hi used size))
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold threshold at err ⊢
  linarith only [err, low, div_pos pos (by positivity : (0 : ℚ) < 2^(b-1))]

variable [Fintype J] [LinearOrder J] {W : J → Input (I ⊕ I)} {order : List I}

theorem priced_candidates (univW : Universal W (6*d)) (cert : Certified f d)
    (all : order.toFinset = univ) (i : I) (b : ℕ) :
    ((candidates W order f i b).card : ℚ) * edgeDensity f i ≤ 2 ^ (b-1) := by
  have cap := candidates_bound univW cert all (i := i)
    (p := (solutions (edge f i)).card) (q := 2 ^ Fintype.card I) (Nat.mul_comm _ _).le b
  rw [edgeDensity, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact_mod_cast cap

def direct (V : H → Input I) (W : J → Input (I ⊕ I)) (order : List I)
    (b : ℕ) (τ : ℚ) (f : Event I) : Finset (Finset I) :=
  (anchors V f b τ).biUnion fun i => candidates W order f i b

theorem direct_size (hit : B ∈ direct V W order b τ f) : B.Nonempty ∧ B.card ≤ b := by
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hit
  exact candidates_size h

theorem direct_mem (univW : Universal W (6*d)) (all : order.toFinset = univ)
    (reg : Direct.Fit.Regular V δ) (shallow : depth t ≤ d)
    (pos : 0 < τ) (prec : ((2 ^ d : ℕ) : ℚ)^2 * δ ≤ threshold b τ)
    (nonempty : B.Nonempty) (size : B.card ≤ b) (sw : Switch t.run B)
    (used : ∀ i ∈ B, Essential t.run i) (active : τ ≤ activity t.run B) :
    B ∈ direct V W order b τ t.run := by
  obtain ⟨i, hi⟩ := nonempty
  exact mem_biUnion.mpr ⟨i, mem_anchors reg shallow pos prec sw hi (used i hi) size active,
    mem_candidates univW ((cert_run t).weaken shallow) all sw hi used size⟩

def directCap (b : ℕ) (τ : ℚ) : ℚ := 2 ^ (b - 1) / threshold b τ ^ 3

theorem direct_bound (univW : Universal W (6*d)) (all : order.toFinset = univ)
    (reg : Direct.Fit.Regular V δ) (up : Monotone t.run) (shallow : depth t ≤ d)
    (pos : 0 < τ) (prec : ((2 ^ d : ℕ) : ℚ)^2 * δ ≤ threshold b τ) :
    ((direct V W order b τ t.run).card : ℚ) ≤ directCap b τ := by
  let U := anchors V t.run b τ
  let η := threshold b τ
  have hp : 0 < η := threshold_pos _ pos
  have dense : ∀ i ∈ U, η ≤ edgeDensity t.run i := fun _ hi => anchor_dense reg shallow prec hi
  have count := count_anchors up hp.le dense
  have cap : ((direct V W order b τ t.run).card : ℚ) * η ≤ U.card * (2 : ℚ)^(b-1) := by
    have sub : (direct V W order b τ t.run).card ≤ ∑ i ∈ U, (candidates W order t.run i b).card :=
      card_biUnion_le
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sub) hp.le).trans
    rw [Nat.cast_sum, sum_mul, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    exact (mul_le_mul_of_nonneg_left (dense i hi) (Nat.cast_nonneg _)).trans
      (priced_candidates univW ((cert_run t).weaken shallow) all i b)
  apply (le_div_iff₀ (pow_pos hp 3)).mpr
  rw [pow_succ, mul_comm (η ^ 2), ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right cap (sq_nonneg _)).trans
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (by positivity) count

end Direct.Section.Price
