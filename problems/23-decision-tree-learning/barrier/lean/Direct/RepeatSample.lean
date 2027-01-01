import Direct.RepeatSampleTails
import Direct.RepeatUnateLoss
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Simultaneous estimates from uniform labeled examples

One statistic is used for each choice of pins, full answer pattern
and tested bit, and one for the positive mass of each face. All are
bounded by two in absolute value. A single sample controls the entire
collection. Only the subsequent use of the signed moments to estimate
pivotal mass requires a unate target.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Sample

/-- Number of independent observations in the stated bound. -/
def size (n D : ℕ) : ℕ := 384 * (n+1) * 2^(16*D)

theorem size_pos (n D : ℕ) : 0 < size n D :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.pow_pos (by decide))

/-- Bernoulli's inequality gives one doubling for every block of
64 · 2^(16D) observations. -/
theorem doubling (D : ℕ) :
    (2 : ℚ) ≤ (1 + (Unate.eta D)^2/64)^(64 * 2^(16*D)) := by
  have unit : ((64 * 2^(16*D) : ℕ) : ℚ) * ((Unate.eta D)^2 / 64) = 1 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Unate.eta, one_div_pow]
    rw [← pow_mul, show 8*D*2 = 16*D by ring, div_div, mul_one_div, mul_comm (64:ℚ)]
    exact div_self (mul_pos (pow_pos zero_lt_two _) (by norm_num)).ne'
  have lo : (-2:ℚ) ≤ (Unate.eta D)^2/64 := by linarith only [sq_nonneg (Unate.eta D)]
  have bound := one_add_mul_le_pow lo (64 * 2^(16*D))
  rw [unit] at bound
  simpa only [one_add_one_eq_two] using bound

theorem growth {n D N : ℕ} (enough : 192 * (n+1) * 2^(16*D) ≤ N) :
    ((2^(3*(n+1)) : ℕ) : ℚ) ≤ (1 + (Unate.eta D)^2/64)^N := by
  have base : (1:ℚ) ≤ 1 + (Unate.eta D)^2/64 := by linarith only [sq_nonneg (Unate.eta D)]
  refine le_trans ?_ (pow_le_pow_right₀ base enough)
  rw [Nat.cast_pow, Nat.cast_ofNat,
    show 192 * (n+1) * 2^(16*D) = (64 * 2^(16*D)) * (3*(n+1)) by ring,
    pow_mul (1 + (Unate.eta D)^2/64)]
  exact pow_le_pow_left₀ zero_le_two (doubling D) _

/-- Signed moments use three indices. Positive label masses use a
single partial assignment. Counting all depths only enlarges the set. -/
abbrev Stat (I : Type) := (Finset I × Input I × I) ⊕ Cut.Face I

theorem margin (I : Type) [DecidableEq I] [Fintype I] :
    6 * Fintype.card (Stat I) ≤ 2^(3 * (Fintype.card I + 1)) := by
  let n := Fintype.card I
  have count : Fintype.card (Stat I) = 2^n * (2^n * n) + 3^n := by
    simp only [Stat, Input, Cut.Face, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_finset, Fintype.card_fun, Fintype.card_bool, Fintype.card_option, n]
  have three : 3^n ≤ 2^n * 2^n := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  rw [count]
  calc
    _ ≤ 6 * (2^n * (2^n * n) + 2^n * 2^n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left three _)
    _ = 6 * (2^n * 2^n) * (n+1) := by ring
    _ ≤ 2^3 * (2^n * 2^n) * 2^n :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) Nat.lt_two_pow_self
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      unfold n
      omega

variable {I J : Type} [DecidableEq I] [Fintype I]

def observation (f : Input I → Bool) : Stat I → Input I → ℚ
  | .inl (S, a, i), x => if Agrees S x a then Unate.signed (x i) (f x) else 0
  | .inr F, x => if Cut.Fits F x ∧ f x = true then 1 else 0

omit [DecidableEq I] [Fintype I] in
theorem bounded (f : Input I → Bool) (t : Stat I) (x : Input I) :
    |observation f t x| ≤ 2 := by
  rcases t with ⟨S, a, i⟩ | F
  · rw [observation]
    split
    · exact Unate.signed_bound _ _
    norm_num
  rw [observation]
  split <;> norm_num

variable [Fintype J]

theorem sufficient (f : Input I → Bool) (D : ℕ) (Q : J → Input I)
    (near : ∀ t, |mean (observation f t ∘ Q) - mean (observation f t)| ≤ Unate.eta D) :
    Unate.GoodMoments f Q (f ∘ Q) D (Unate.eta D) ∧
    Unate.GoodLabels f Q (f ∘ Q) D (Unate.eta D) := by
  constructor
  · intro S _ a i _
    exact near (.inl (S, a, i))
  intro F _
  simpa only [mean, Function.comp_apply, observation, sum_boole, Unate.labelMass, id_eq]
    using near (.inr F)

/-- The proof works for any finite observation index set above this
threshold. Equal input words at different indices count separately. -/
theorem uniform_estimates (J : Type) [DecidableEq J] [Fintype J] (f : Input I → Bool) (D : ℕ)
    (enough : 192 * (Fintype.card I + 1) * 2^(16*D) ≤ Fintype.card J) :
    2 * Fintype.card (J → Input I) ≤
      3 * (univ.filter fun Q : J → Input I =>
        Unate.GoodMoments f Q (f ∘ Q) D (Unate.eta D) ∧
        Unate.GoodLabels f Q (f ∘ Q) D (Unate.eta D)).card := by
  have pos : 0 < Fintype.card J :=
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))
      (Nat.pow_pos (by decide))).trans_le enough
  letI : Nonempty J := Fintype.card_pos_iff.mp pos
  have lower : 0 ≤ Unate.eta D := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  have upper : Unate.eta D ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  exact simultaneous_finite (observation f) _ (bounded f) lower upper (growth enough)
    (Nat.pow_pos (by decide)) (margin I) (sufficient f D)

/-- At least two thirds of all ordered samples satisfy both accuracy
events. The only input is the Boolean target and the depth parameter. -/
theorem simultaneous (f : Input I → Bool) (D : ℕ) :
    2 * Fintype.card (Fin (size (Fintype.card I) D) → Input I) ≤
      3 * (univ.filter fun Q : Fin (size (Fintype.card I) D) → Input I =>
        Unate.GoodMoments f Q (f ∘ Q) D (Unate.eta D) ∧
        Unate.GoodLabels f Q (f ∘ Q) D (Unate.eta D)).card := by
  have enough : 192 * (Fintype.card I + 1) * 2^(16*D) ≤
      Fintype.card (Fin (size (Fintype.card I) D)) := by
    rw [Fintype.card_fin, size]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  exact uniform_estimates (Fin (size (Fintype.card I) D)) f D enough

end Direct.Repetition.Sample
