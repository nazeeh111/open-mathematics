import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Integer exponential-moment bounds for the ideal, finite sampler.
No logarithms, real-valued probabilities or analysis are needed. -/

open Finset
open scoped BigOperators

namespace UniformBarrier.Sampling

private theorem ratio (r k : ℕ) :
    r * (r+1)^k ≤ r*r^k + k*(r+1)^k := by
  induction k
  · simp
  rename_i k ih
  rw [pow_succ, pow_succ r]
  linarith only [Nat.mul_le_mul_left r ih, Nat.zero_le ((k+1)*(r+1)^k)]

private theorem quarter {r : ℕ} (pos : 0 < r) :
    3 * (4*r+1)^r ≤ 4 * (4*r)^r := by
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [ratio (4*r) r]

private theorem bernoulli (r h : ℕ) : (r+h)*r^h ≤ r*(r+1)^h := by
  induction h
  · simp
  rename_i h ih
  rw [pow_succ, pow_succ (r+1)]
  linarith only [Nat.mul_le_mul_left r ih,
    Nat.mul_le_mul_left r (Nat.pow_le_pow_left (Nat.le_succ r) h)]

private theorem compare_power {r : ℕ} (hr : 0 < r) :
    81 * (r+1)^r ≤ 256 * r^r := by
  have raw : (r+1)*(4*r)^4 ≤ r*(4*r+1)^4 := by
    nlinarith [Nat.zero_le (r^2), Nat.zero_le (r^3)]
  have a := Nat.pow_le_pow_left raw r
  have b := Nat.pow_le_pow_left (quarter hr) 4
  rw [mul_pow, mul_pow r, pow_right_comm (4*r) 4 r, pow_right_comm (4*r+1) 4 r] at a
  rw [mul_pow, mul_pow 4] at b
  apply Nat.le_of_mul_le_mul_right _
    (Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (by decide : 0 < 4) hr) (n := r)) (n := 4))
  linarith only [Nat.mul_le_mul_left 81 a, Nat.mul_le_mul_left (r^r) b]

private theorem moment_unit {r : ℕ} (hr : 0 < r) :
    2 * ((r+1)^r)^4 ≤ 2^8 * (r^r)^4 := by
  have h := Nat.pow_le_pow_left (compare_power hr) 4
  rw [mul_pow, mul_pow 256] at h
  linarith only [h, Nat.zero_le ((r^r)^4)]

private theorem block {r h S a : ℕ} (hr : 0 < r) (cap : a*r ≤ S*h) :
    2^h * (S+a)^(r*4) ≤ (2^8)^h * S^(r*4) := by
  have x : (S+a)*r^h ≤ S*(r+1)^h := by
    apply Nat.le_of_mul_le_mul_left _ hr
    linarith only [Nat.mul_le_mul_right (r^h) cap,
      Nat.mul_le_mul_left S (bernoulli r h)]
  have v := Nat.pow_le_pow_left x (r*4)
  rw [mul_pow, mul_pow S] at v
  have w := Nat.pow_le_pow_left (moment_unit hr) h
  rw [mul_pow, mul_pow (2^8)] at w
  have swap : ∀ u : ℕ, (u^h)^(r*4) = ((u^r)^4)^h := by
    intro u
    simp only [← pow_mul, mul_comm h (r*4)]
  rw [swap,swap] at v
  apply Nat.le_of_mul_le_mul_right _
    (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos hr (n := r)) (n := 4)) (n := h))
  linarith only [Nat.mul_le_mul_left (2^h) v, Nat.mul_le_mul_left (S^(r*4)) w]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def hits {m : ℕ} (A : Finset Ω) (x : Fin m → Ω) : ℕ :=
  (univ.filter fun i => x i ∈ A).card

theorem moment (A : Finset Ω) (m : ℕ) :
    (∑ x : Fin m → Ω, 2^hits A x) = (Fintype.card Ω + A.card)^m := by
  let w := fun z => if z ∈ A then (2:ℕ) else 1
  have single : ∑ z, w z = Fintype.card Ω + A.card := by
    have hw : ∀ z, w z = 1 + if z ∈ A then (1:ℕ) else 0 := by
      intro z
      by_cases h : z ∈ A <;> simp [w,h]
    simp_rw [hw]
    simp [Finset.sum_add_distrib]
  have factor : ∀ x : Fin m → Ω, ∏ i, w (x i) = 2^hits A x := by
    intro x
    unfold w
    rw [Finset.prod_ite]
    simp [hits]
  have eq := Fintype.prod_sum (fun (_ : Fin m) (z : Ω) => w z)
  simpa only [factor, single, Finset.prod_const, card_univ, Fintype.card_fin] using eq.symm

theorem markov {m u : ℕ} (A : Finset Ω) (S : Finset (Fin m → Ω))
    (high : ∀ x ∈ S, u ≤ hits A x) :
    S.card * 2^u ≤ (Fintype.card Ω + A.card)^m := by
  have h := sum_le_sum (s := S) (f := fun _ => 2^u) (g := fun x => (2:ℕ)^hits A x)
    (fun x hx => Nat.pow_le_pow_right (by decide) (high x hx))
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h
  rw [← moment]
  exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _))

/-- If an event has probability at most h/r, in m = 4rt
independent draws, reaching 8ht hits costs a factor at least 2^(ht).
The exceptional set S can be any subset of the upper tail. -/
theorem tail {m r h t : ℕ} (A : Finset Ω) (S : Finset (Fin m → Ω))
    (hr : 0 < r) (cap : A.card*r ≤ Fintype.card Ω*h)
    (sample : m = r*4*t) (high : ∀ x ∈ S, 8*h*t ≤ hits A x) :
    2^(h*t) * S.card ≤ Fintype.card (Fin m → Ω) := by
  have estimate := Nat.pow_le_pow_left (block hr cap) t
  rw [mul_pow, mul_pow ((2^8)^h)] at estimate
  simp only [← pow_mul, ← sample] at estimate
  have cut := markov A S high
  rw [Fintype.card_fun, Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := 8*h*t))
  linarith only [estimate, Nat.mul_le_mul_left (2^(h*t)) cut]

/-- Union bound at a fixed numerical confidence, with no division.
The sets can overlap arbitrarily. -/
theorem many {m r h t : ℕ} {J : Type} [Fintype J]
    (event : J → Finset Ω) (failure : J → Finset (Fin m → Ω))
    (hr : 0 < r) (cap : ∀ j, (event j).card*r ≤ Fintype.card Ω*h)
    (sample : m = r*4*t)
    (high : ∀ j x, x ∈ failure j → 8*h*t ≤ hits (event j) x)
    (count : 24*Fintype.card J ≤ 2^(h*t)) :
    24 * (univ.biUnion failure).card ≤ Fintype.card (Fin m → Ω) := by
  have hs := sum_le_sum (s := univ) (fun j _ =>
    tail (event j) (failure j) hr (cap j) sample (high j))
  rw [← Finset.mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ] at hs
  have tot := (Nat.mul_le_mul_left (2^(h*t))
    (card_biUnion_le (s := univ) (t := failure))).trans hs
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := h*t))
  linarith only [Nat.mul_le_mul_left 24 tot, Nat.mul_le_mul_right (Fintype.card (Fin m → Ω)) count]

end UniformBarrier.Sampling
