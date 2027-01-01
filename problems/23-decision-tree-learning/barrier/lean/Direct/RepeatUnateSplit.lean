import Direct.RepeatUnateSlack

/-!
# Reliable and retained splits

A split that passes the two empirical tests has enough absolute pivotal
mass for the density bound, and enough relative mass for the common-set
argument. Conversely, an unmarked occurrence whose influence stays large
after earlier pins are dropped passes both tests. The two implications
hold for any estimates with the simultaneous error bound.
-/

open Finset UniformBarrier Direct.Repetition.Pivot
open scoped Classical
noncomputable section
namespace Direct.Repetition.Unate

variable {I J : Type} [DecidableEq I] [Fintype I] {D m : ℕ} {τ η : ℚ}
  {S T : Finset I} {a b : Input I} {i : I}
  {est : Finset I → Input I → I → ℚ} {f : Input I → Bool}

theorem probability_nonneg (E : Finset (Input I)) : 0 ≤ probability E :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem probability_mono {E H : Finset (Input I)} (sub : E ⊆ H) :
    probability E ≤ probability H :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (Nat.cast_nonneg _)

theorem probability_univ : probability (univ : Finset (Input I)) = 1 := by
  have pos : (0:ℚ) < Fintype.card (Input I) := Nat.cast_pos.mpr Fintype.card_pos
  rw [probability, card_univ, div_self pos.ne']

/-- Moving the factor 2^k across the inequality leaves an integer comparison. -/
theorem probability_scale (E H : Finset (Input I)) (k : ℕ) :
    probability E / 2^k ≤ probability H ↔ E.card ≤ H.card * 2^k := by
  have pos : (0:ℚ) < Fintype.card (Input I) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ (pow_pos zero_lt_two _), probability, probability, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right pos]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_le (α := ℚ) (m := E.card) (n := H.card * 2^k))

theorem face_card (S : Finset I) (a : Input I) :
    (face S a).card * 2^S.card = Fintype.card (Input I) := by
  refine le_antisymm (pinned_bound _ _ a (fun _ hx => (mem_filter.mp hx).2)) ?_
  have fill := refill_bound univ (face S a) S a (fun _ _ =>
    mem_filter.mpr ⟨mem_univ _, fun j hj => by simp [overwrite, hj]⟩)
  simpa only [card_univ] using fill

theorem probability_face (S : Finset I) (a : Input I) :
    2^S.card * probability (face S a) = 1 := by
  have pos : (0:ℚ) < Fintype.card (Input I) := Nat.cast_pos.mpr Fintype.card_pos
  rw [probability, ← mul_div_assoc, div_eq_iff pos.ne', one_mul, mul_comm]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n:ℚ)) (face_card S a)

theorem conditional_le_one {E : Finset (Input I)} (sub : E ⊆ face S a) :
    2^S.card * probability E ≤ 1 :=
  (mul_le_mul_of_nonneg_left (probability_mono sub)
    (pow_nonneg zero_le_two _)).trans_eq (probability_face S a)

/-- Forgetting constraints can only increase joint pivotal mass. -/
theorem mass_weaken (pins : S ⊆ T) (same : Agrees S b a) :
    mass f T b i ≤ mass f S a i := by
  apply probability_mono
  intro x hx
  obtain ⟨onFace, pivot⟩ := mem_inter.mp hx
  have fit := (mem_filter.mp onFace).2
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun j hj =>
    (fit j (pins hj)).trans (same j hj)⟩, pivot⟩

theorem raw_iff (f : Input I → Bool) (S : Finset I) (a : Input I) (i : I) (k : ℕ) :
    1 / 2^k ≤ mass f S a i ↔
      Fintype.card (Input I) ≤ (face S a ∩ pivots f i).card * 2^k := by
  simpa only [probability_univ, card_univ, mass] using
    probability_scale univ (face S a ∩ pivots f i) k

theorem popular_iff (f : Input I → Bool) (S : Finset I) (a : Input I) (i : I) (k : ℕ) :
    mass f ∅ a i / 2^k ≤ mass f S a i ↔
      (pivots f i).card ≤ (face S a ∩ pivots f i).card * 2^k := by
  rw [mass_empty, mass, probability_scale]

/-- Conditional probability of a pivotal word on this face. -/
def influence (f : Input I → Bool) (S : Finset I) (a : Input I) (i : I) : ℚ :=
  2^S.card * mass f S a i

theorem Accurate.conditional (acc : Accurate f est D η) (width : S.card ≤ D)
    (free : i ∉ S) (a : Input I) :
    |clip (2^S.card * est S a i) - influence f S a i| ≤ 2^D * η :=
  conditional_close width (probability_nonneg _) (conditional_le_one inter_subset_left)
    (acc S width a i free)

theorem Accurate.root (acc : Accurate f est D η) (a : Input I) (i : I) :
    |est ∅ a i - mass f ∅ a i| ≤ η :=
  acc ∅ (by simp) a i (by simp)

/-- The local test uses a clipped conditional estimate. The global test
compares unconditioned estimates and is omitted at the full cutoff. -/
structure Accepted (est : Finset I → Input I → I → ℚ) (D m : ℕ) (τ : ℚ)
    (S : Finset I) (a : Input I) (i : I) : Prop where
  width : S.card < D
  free : i ∉ S
  local_ok : 3 * τ / 4 ≤ clip (2^S.card * est S a i)
  global_ok : m < D → est ∅ a i / 2^(m+1) ≤ est S a i

/-- The three reliability bounds, with the last two in cardinality form. -/
theorem Accepted.reliable (pass : Accepted est D m τ S a i) (acc : Accurate f est D η)
    (h : Slack D τ η) :
    τ / 2 ≤ influence f S a i ∧
    Fintype.card (Input I) ≤ (face S a ∩ pivots f i).card * 2^(3*D) ∧
    (m < D → (pivots f i).card ≤ (face S a ∩ pivots f i).card * 2^(m+2)) := by
  have width := pass.width.le
  have close := (abs_le.mp (acc.conditional width pass.free a)).2
  have strong : τ / 2 ≤ influence f S a i := by
    linarith only [pass.local_ok, close, h.conditional]
  have raw : 1 / 2^(3*D) ≤ mass f S a i := h.raw width strong
  refine ⟨strong, (raw_iff f S a i _).mp raw, fun small => (popular_iff f S a i _).mp ?_⟩
  exact popular_of_pass (acc S width a i pass.free) (acc.root a i)
    (h.tiny.trans raw) (pass.global_ok small)

/-- The original occurrence uses pins T with answers b. Only S with
answers a remain. The local hypothesis is needed on this latter face. -/
theorem retained (acc : Accurate f est D η) (h : Slack D τ η)
    (width : T.card < D) (free : i ∉ T) (pins : S ⊆ T) (same : Agrees S b a)
    (strong : τ ≤ influence f S a i)
    (unmarked : m < D → (pivots f i).card ≤ (face T b ∩ pivots f i).card * 2^m) :
    Accepted est D m τ S a i := by
  have short := (card_le_card pins).trans_lt width
  have unused : i ∉ S := fun hi => free (pins hi)
  refine ⟨short, unused, ?_, fun small => ?_⟩
  · have close := (abs_le.mp (acc.conditional short.le unused a)).1
    linarith only [strong, close, h.conditional]
  have half : τ / 2 ≤ influence f S a i := by linarith only [h.nonneg, strong]
  have raw : 1 / 2^(3*D) ≤ mass f S a i := h.raw short.le half
  apply pass_of_popular (acc S short.le a i unused) (acc.root a i) (h.tiny.trans raw)
  have pop := (popular_iff f T b i m).mpr (unmarked small)
  rw [mass_empty] at pop ⊢
  exact pop.trans (mass_weaken pins same)

/-- A common set of at most 5D names covers all but R pins for at least
a 2^(-2D) fraction of any indexed family admitting the same next bit. -/
theorem accepted_family {A : Type} (acc : Accurate f est D η) (h : Slack D τ η)
    (i : I) (U : Finset A) (supp : A → Finset I) (value : A → Input I)
    (pass : ∀ u ∈ U, Accepted est D m τ (supp u) (value u) i) :
    ∃ B : Finset I, B.card ≤ 5*D ∧ U.card ≤ 2^(2*D) *
      (U.filter fun u => (supp u \ B).card ≤ min D (4*(m+2))).card :=
  Dense.pivotal_family f i U supp value (m := m) (D := D)
    (fun u hu => (pass u hu).width.le)
    (fun u hu => ((pass u hu).reliable acc h).2.1)
    (fun small u hu => ((pass u hu).reliable acc h).2.2 (by omega))

/-- Specialization to the signed sample means and the prescribed τ and η.
There are no orientation arguments to the acceptance rule. -/
theorem GoodMoments.family [Fintype J] {Q : J → Input I} {label : J → Bool}
    {s : ℕ} {ε : ℚ} {A : Type} (good : GoodMoments f Q label D (eta D))
    (u : IsUnate f) (pos : 1 ≤ s) (unit : ε ≤ 1) (scale : 16*s ≤ ε * 2^D)
    (i : I) (U : Finset A) (supp : A → Finset I) (value : A → Input I)
    (pass : ∀ j ∈ U, Accepted (empirical Q label) D m (tau D ε) (supp j) (value j) i) :
    ∃ B : Finset I, B.card ≤ 5*D ∧ U.card ≤ 2^(2*D) *
      (U.filter fun j => (supp j \ B).card ≤ min D (4*(m+2))).card :=
  accepted_family (good.accurate u) (budget_slack pos unit scale) i U supp value pass

end Direct.Repetition.Unate
