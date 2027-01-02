import Direct.SectionMaskEstimate
import Direct.RepeatSampleTails
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Random sampling for mask windows

An ordered sample is a function from a finite set of observation indices
to the seed space. The rational product bound for sample means applies to
the indicator of each individual window. With reciprocal accuracy `2n`,
a block of `64 (2n)²` observations gains one bit in the failure bound.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

open Direct.Repetition.Sample (mean bad_count)

variable {Ω X A : Type} [Fintype Ω] [Fintype X] [Nonempty Ω] [Nonempty X]

def indicator (E : Finset Ω) (z : Ω) : ℚ := if z ∈ E then 1 else 0

theorem accurate_of_mean {n : ℕ} (pos : 0 < n) (draw : X → Ω) (E : Finset Ω)
    (near : |mean (indicator E ∘ draw) - mean (indicator E)| ≤ 1 / (2 * (n : ℚ))) :
    Accurate n draw E := by
  have mx : mean (indicator E ∘ draw) = (observedCount draw E : ℚ) / Fintype.card X := by
    simp only [mean, indicator, Function.comp_apply, sum_boole, observedCount]
  have mo : mean (indicator E) = (E.card : ℚ) / Fintype.card Ω := by
    simp [mean, indicator, sum_boole]
  have px : (0 : ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have po : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have pn : (0 : ℚ) < 2 * n := mul_pos zero_lt_two (Nat.cast_pos.mpr pos)
  rw [mx, mo, div_sub_div _ _ px.ne' po.ne', abs_div, abs_of_pos (mul_pos px po),
    div_le_div_iff₀ (mul_pos px po) pn, one_mul] at near
  have bound : |(2 * (n : ℚ)) *
      (observedCount draw E * (Fintype.card Ω : ℚ) - Fintype.card X * (E.card : ℚ))| ≤
      (Fintype.card X : ℚ) * Fintype.card Ω := by
    rw [abs_mul, abs_of_pos pn, mul_comm]
    exact near
  constructor
  · apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    linarith only [(abs_le.mp bound).2]
  · apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    linarith only [(abs_le.mp bound).1]

private theorem sample_growth {n b m : ℕ} (pos : 0 < n)
    (size : 64 * (2 * n) ^ 2 * b ≤ m) :
    ((2 ^ b : ℕ) : ℚ) ≤ (1 + (1 / (2 * (n : ℚ))) ^ 2 / 64) ^ m := by
  let v : ℚ := (1 / (2 * (n : ℚ))) ^ 2 / 64
  have nn : 0 ≤ v := div_nonneg (sq_nonneg _) (by norm_num)
  have pn : (0 : ℚ) < 2 * n := mul_pos zero_lt_two (Nat.cast_pos.mpr pos)
  have unit : ((64 * (2 * n) ^ 2 : ℕ) : ℚ) * v = 1 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, v, one_div_pow]
    rw [mul_assoc, ← mul_div_assoc, mul_one_div, div_self (pow_pos pn _).ne']
    norm_num
  have dbl : (2 : ℚ) ≤ (1 + v) ^ (64 * (2 * n) ^ 2) := by
    have low : (-2 : ℚ) ≤ v := by linarith only [nn]
    have h := one_add_mul_le_pow low (64 * (2 * n) ^ 2)
    rw [unit] at h
    simpa only [one_add_one_eq_two] using h
  refine le_trans ?_ (pow_le_pow_right₀ (le_add_of_nonneg_right nn) size)
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  exact pow_le_pow_left₀ zero_le_two dbl _

variable [DecidableEq X] [Fintype A]

/-- The failure fraction is at most `1/t` for positive `t`. The observations
are shared between all events, and the events need no independence. -/
theorem inaccurate_count (events : A → Finset Ω) {n b t : ℕ} (pos : 0 < n)
    (size : 64 * (2 * n) ^ 2 * b ≤ Fintype.card X)
    (margin : 2 * Fintype.card A * t ≤ 2 ^ b) :
    t * (univ.filter fun draw : X → Ω => ¬ ∀ a, Accurate n draw (events a)).card ≤
      Fintype.card (X → Ω) := by
  let eta := 1 / (2 * (n : ℚ))
  let event := fun a => indicator (events a)
  let fail := fun a => univ.filter fun d : X → Ω =>
    ¬ |mean (event a ∘ d) - mean (event a)| ≤ eta
  let bad := univ.filter fun d : X → Ω => ¬ ∀ a, Accurate n d (events a)
  have sub : bad ⊆ univ.biUnion fail := by
    intro d hd
    have miss := (mem_filter.mp hd).2
    by_contra none
    apply miss
    intro a
    apply accurate_of_mean pos
    by_contra inaccurate
    exact none (mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, inaccurate⟩⟩)
  have lower : 0 ≤ eta := div_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  have upper : eta ≤ 1 := by
    have one : 1 ≤ (n : ℚ) := by exact_mod_cast pos
    exact div_le_self zero_le_one (by linarith only [one])
  have small (a : A) (x : Ω) : |event a x| ≤ 2 := by
    simp only [event, indicator]
    split <;> norm_num
  have bound : 2 ^ b * bad.card ≤ Fintype.card A * (2 * Fintype.card (X → Ω)) := by
    calc
      _ ≤ 2 ^ b * ∑ a, (fail a).card :=
        Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ a, 2 ^ b * (fail a).card := mul_sum _ _ _
      _ ≤ ∑ _ : A, 2 * Fintype.card (X → Ω) :=
        sum_le_sum fun a _ => bad_count X (event a) (small a) lower upper (sample_growth pos size)
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := b) (by decide : 0 < 2))
  calc
    _ = t * (2 ^ b * bad.card) := Nat.mul_left_comm _ _ _
    _ ≤ t * (Fintype.card A * (2 * Fintype.card (X → Ω))) := Nat.mul_le_mul_left _ bound
    _ = 2 * Fintype.card A * t * Fintype.card (X → Ω) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ margin

open Growth (Word Block Projection height target entries wrongColumn)

variable {H Y I : Type} {r : ℕ} [Fintype H] [Fintype Y] [Fintype I]

/-- At a fixed component and mask the sampled answer has error probability
at most `1/t` under independent uniform draws. Only the actual Boolean
readings are used in the test. -/
theorem sampled_error {f g : I → Word H → Word Y → Fin r → Bool}
    {L : Word H → Block I r} {P : Word Y → Projection r}
    {C : Finset H} {w T n b t : ℕ}
    (factor : ∀ h y, entries g h y = L h * P y)
    (noGrowth : height (Growth.stack L C) ≤ height L)
    (width : Fintype.card H ≤ w)
    (dense : Fintype.card (Word Y) ≤ 2 ^ T * (Growth.good P).card)
    (room : 2 * (2 * 2 ^ (2 * (w + T))) *
      (Fintype.card (Witness (height L) (Word C) I) + 1) ≤ n)
    (few : 2 * n * (2 * ∑ j, (wrongColumn f g j).card) < Fintype.card (Word Y))
    (size : 64 * (2 * n) ^ 2 * b ≤ Fintype.card X)
    (margin : 2 * Fintype.card (Witness (height L) (Word C) I) * t ≤ 2 ^ b)
    (D : Finset H) (E : Finset Y) :
    t * (univ.filter fun draw : X → Seeds H E =>
      ¬ (sampled (height L) n (entries f) C D E draw ↔
        Positive (height L) (shortBlocks L C) (overwrite (D ∩ target L)))).card ≤
      Fintype.card (X → Seeds H E) := by
  have pos : 0 < n := lt_of_lt_of_le (by positivity) room
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (inaccurate_count (windowEvent (height L) (entries f) C D E) pos size margin)
  intro draw fail
  refine mem_filter.mpr ⟨mem_univ _, fun accurate => (mem_filter.mp fail).2 ?_⟩
  exact sampled_iff factor noGrowth width dense room few accurate

end Direct.Section.Mask
