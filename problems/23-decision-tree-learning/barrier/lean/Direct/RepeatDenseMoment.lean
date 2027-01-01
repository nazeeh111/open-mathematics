import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Intersections of popular events

Draw uniformly and independently from an indexed finite family of events.
The moment calculation works for an arbitrary probability vector on a
finite space. We keep sums over ordered tuples, clearing the denominator
from the uniform draws. The final bound counts tuples in natural numbers.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Repetition.Dense

variable {X A K : Type} [Fintype X] [Fintype A] [Field K]

/-- Probability of an event for a vector of point masses. -/
def mass (w : X → K) (p : X → Prop) : K :=
  ∑ x ∈ univ.filter p, w x

/-- All members of the tuple satisfy the predicate. -/
def allDraws (p : A → Prop) {t : ℕ} (q : Fin t → A) : Prop :=
  ∀ i, p (q i)

/-- Mass of the intersection of all events drawn, allowing repetitions. -/
def overlap (w : X → K) (hit : A → X → Prop) {t : ℕ} (q : Fin t → A) : K :=
  mass w fun x => allDraws (fun f => hit f x) q

/-- The number of events containing a given point. -/
def degree (hit : A → X → Prop) (x : X) : ℕ :=
  (univ.filter fun f => hit f x).card

theorem card_all (p : A → Prop) (t : ℕ) :
    (univ.filter fun q : Fin t → A => allDraws p q).card =
      (univ.filter p).card ^ t := by
  let e : {q : Fin t → A // allDraws p q} ≃ (Fin t → {f // p f}) :=
    ⟨fun q i => ⟨q.val i, q.property i⟩, fun q => ⟨fun i => (q i).val, fun i => (q i).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype] using
    Fintype.card_congr e

theorem sum_mass (w : X → K) (hit : A → X → Prop) :
    (∑ f, mass w (hit f)) = ∑ x, w x * degree hit x := by
  simp only [mass, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- Double counting incidences between words and ordered tuples gives
the power moment exactly, including the empty tuple. -/
theorem sum_overlap (w : X → K) (hit : A → X → Prop) (t : ℕ) :
    (∑ q : Fin t → A, overlap w hit q) = ∑ x, w x * (degree hit x : K) ^ t := by
  simp only [overlap, mass, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter (fun q : Fin t → A => allDraws (fun f => hit f x) q) (fun _ => w x),
    sum_const, nsmul_eq_mul, card_all (fun f => hit f x), Nat.cast_pow,
    mul_comm]
  rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- A supporting line for a natural power on the nonnegative half-line.
The induction step leaves a nonnegative multiple of a square. -/
theorem supporting_line {a : K} (ha : 0 ≤ a) (t : ℕ) :
    ∃ c : K, 0 ≤ c ∧ ∀ x : K, 0 ≤ x → a ^ t + c * (x - a) ≤ x ^ t := by
  induction t with
  | zero => exact ⟨0, le_rfl, fun _ _ => by simp⟩
  | succ t ih =>
    obtain ⟨c, hc, line⟩ := ih
    refine ⟨a * c + a ^ t, add_nonneg (mul_nonneg ha hc) (pow_nonneg ha _), fun x hx => ?_⟩
    calc
      _ ≤ a ^ (t+1) + (a * c + a ^ t) * (x - a) + c * (x - a) ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _))
      _ = (a ^ t + c * (x - a)) * x := by rw [pow_succ]; ring
      _ ≤ x ^ t * x := mul_le_mul_of_nonneg_right (line x hx) hx
      _ = _ := (pow_succ x t).symm

/-- Weighted Jensen inequality with a lower bound on the first moment. -/
theorem power_moment (w g : X → K) (hw : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1)
    (hg : ∀ x, 0 ≤ g x) {a : K} (ha : 0 ≤ a) (mean : a ≤ ∑ x, w x * g x)
    (t : ℕ) : a ^ t ≤ ∑ x, w x * g x ^ t := by
  obtain ⟨c, hc, line⟩ := supporting_line ha t
  calc
    _ ≤ a ^ t + c * ((∑ x, w x * g x) - a) :=
      le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr mean))
    _ = ∑ x, w x * (a ^ t + c * (g x - a)) := by
      simp only [mul_add, mul_left_comm (w _) c, mul_sub (w _), sum_add_distrib,
        sum_sub_distrib, ← mul_sum, ← sum_mul, norm, one_mul]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (line (g x) (hg x)) (hw x)

/-- If every event has mass at least δ, then the average intersection
mass of t independent draws is at least δ to the power t. -/
theorem intersection_moment (w : X → K) (hit : A → X → Prop)
    (hw : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1) {δ : K} (hδ : 0 ≤ δ)
    (popular : ∀ f, δ ≤ mass w (hit f)) (t : ℕ) :
    ((Fintype.card A : K) * δ) ^ t ≤ ∑ q : Fin t → A, overlap w hit q := by
  rw [sum_overlap]
  refine power_moment w (fun x => degree hit x) hw norm (fun _ => Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hδ) ?_ t
  rw [← sum_mass, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun f _ => popular f

theorem mass_le_one (w : X → K) (hw : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1)
    (p : X → Prop) : mass w p ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hw x)).trans_eq norm

/-- For a dyadic mass guarantee, many intersections retain more than
half of the guaranteed mean. Both sides count ordered tuples. -/
theorem popular_intersections (w : X → K) (hit : A → X → Prop)
    (hw : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1) {a : ℕ}
    (popular : ∀ f, 1 ≤ mass w (hit f) * 2 ^ a) (t : ℕ) :
    Fintype.card A ^ t ≤
      (univ.filter fun q : Fin t → A => 1 < overlap w hit q * 2 ^ (a*t+1)).card *
        2 ^ (a*t+1) := by
  have two : (0 : K) < 2 := by norm_num
  have first := intersection_moment w hit hw norm
    (div_nonneg zero_le_one (pow_pos two a).le)
    (fun f => (div_le_iff₀ (pow_pos two a)).mpr (popular f)) t
  rw [mul_one_div, div_pow, ← pow_mul, div_le_iff₀ (pow_pos two _)] at first
  let high (q : Fin t → A) := 1 < overlap w hit q * 2 ^ (a*t+1)
  have upper : (∑ q : Fin t → A, overlap w hit q) * 2 ^ (a*t+1) ≤
      (Fintype.card A : K) ^ t + ((univ.filter high).card : K) * 2 ^ (a*t+1) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ q : Fin t → A, ((1 : K) + if high q then 2 ^ (a*t+1) else 0) := by
        refine sum_le_sum fun q _ => ?_
        by_cases h : high q
        · rw [if_pos h]
          have small : overlap w hit q ≤ 1 :=
            mass_le_one w hw norm _
          exact (mul_le_of_le_one_left (pow_pos two _).le small).trans
            (le_add_of_nonneg_left zero_le_one)
        rw [if_neg h, add_zero]
        exact le_of_not_gt h
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fun,
          Fintype.card_fin, Nat.cast_pow, ← sum_filter, sum_const, nsmul_eq_mul]
  apply (Nat.cast_le (α := K)).mp
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  change (Fintype.card A : K) ^ t ≤ ((univ.filter high).card : K) * 2 ^ (a*t+1)
  calc
    _ ≤ (∑ q : Fin t → A, overlap w hit q) * 2 ^ (a*t+1) - (Fintype.card A : K) ^ t := by
      rw [pow_succ (2 : K) (a*t)]
      linarith only [first]
    _ ≤ _ := sub_le_iff_le_add'.mpr upper

end Direct.Repetition.Dense
