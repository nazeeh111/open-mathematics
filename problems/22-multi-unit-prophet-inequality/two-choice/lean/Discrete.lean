import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The signed two-choice identity and the discrete summation-by-parts
calculation. Indices of the visiting vector are shifted by one relative
to the paper so that 0 is the terminal distribution. Each vector stores
the one-slot and two-slot entries in that order.

All arrays here are arbitrary, with no law or optimality assumptions.
The visits and call fields are actually computed by the two recurrences.
The identification of the offline functional from contact is in the paper.
-/

namespace Prophet58.Discrete
open Finset

abbrev Row := ℝ × ℝ
abbrev Tape := ℕ → Row

def visitStep (x a : Row) : Row :=
  ((1 - a.1) * x.1 + a.2 * x.2, (1 - a.2) * x.2)

def fieldStep (t s : Row) : Row :=
  ((1 - s.1) * t.1, t.2 - s.2 * (t.2 - t.1))

def visits' (a : Tape) (n : ℕ) : ℕ → Row
  | 0 => (0, 1)
  | k+1 => visitStep (visits' a n k) (a (n - (k+1)))

def visits (a : Tape) (n i : ℕ) := visits' a n (n - i)

def field (s : Tape) : ℕ → Row
  | 0 => (1, 1)
  | i+1 => fieldStep (field s i) (s i)

theorem visits_step (a : Tape) {n i : ℕ} (hi : i < n) :
    visits a n i = visitStep (visits a n (i+1)) (a i) := by
  unfold visits
  rw [show n-i = n-(i+1)+1 by omega, visits', show n-(n-(i+1)+1)=i by omega]

def slots (x : Row) := x.1 + 2*x.2
def live (x : Row) := x.1 + x.2
def pair (x t : Row) := x.1*t.1 + x.2*t.2
def dropTerm (x a t : Row) := x.1*a.1*t.1 + x.2*a.2*(t.2-t.1)
def defectOne (x a s t : Row) := x.1*(a.1-s.1)*t.1
def defectTwo (x a s t : Row) := x.2*(a.2-s.2)*(t.2-t.1)
def defect (x a s t : Row) := defectOne x a s t + defectTwo x a s t

theorem defect_increment (x a s t : Row) :
    pair x (fieldStep t s) - pair (visitStep x a) t = defect x a s t := by
  unfold defect defectOne defectTwo pair visitStep fieldStep
  dsimp
  ring

theorem visit_increment (x a t : Row) :
    pair x t - pair (visitStep x a) t = dropTerm x a t := by
  unfold dropTerm pair visitStep
  dsimp
  ring

/-- Increase of the coefficient on the second log odds. -/
theorem second_increment (x a s t : Row) :
    x.2*((fieldStep t s).2 - (fieldStep t s).1) -
      (visitStep x a).2*(t.2-t.1) =
    defectTwo x a s t + x.2*s.1*t.1 := by
  unfold defectTwo visitStep fieldStep
  dsimp
  ring

def offset (x a t : Row) (h c : ℝ) :=
  x.1*(a.1-2*h)*(t.1-c) + x.2*(a.2-2*h)*(t.2-c)

def pot (x t : Row) (c u : ℝ) :=
  c * slots x - x.2*t.2 + (2*u-1)*pair x t

def pricedError (x a s t : Row) (u : ℝ) :=
  2*(1-u)*defect x a s t - defectOne x a s t

theorem local_identity (x a s t : Row) (h c u : ℝ) :
    dropTerm x a t - offset x a t h c =
    (pot x (fieldStep t s) c (u+h) - pot (visitStep x a) t c u)
      + pricedError x a s t (u+h) + 2*h*dropTerm x a t - 2*h*c*live x := by
  unfold pricedError defect defectOne defectTwo pot dropTerm offset
    visitStep fieldStep pair slots live
  dsimp
  ring

variable (n : ℕ) (a s : Tape) (h c : ℝ)

def ratio := h * ∑ i ∈ range n, live (visits a n (i+1))

def onlineSum := ∑ i ∈ range n, dropTerm (visits a n (i+1)) (a i) (field s i)

def offlineSum :=
  (∑ i ∈ range n, offset (visits a n (i+1)) (a i) (field s i) h c) +
    (slots (visits a n 0) - 2 + 2 * ratio n a h)*(1-c)

def timeError :=
  ∑ i ∈ range n, pricedError (visits a n (i+1)) (a i) (s i)
    (field s i) (((i:ℝ)+1)*h)

/-- The exact, finite signed identity for the two rows. -/
theorem signed_identity (hn : (n:ℝ)*h = 1) :
    onlineSum n a s - offlineSum n a s h c =
    2*(1-ratio n a h) + 2*h*onlineSum n a s + timeError n a s h := by
  let Z : ℕ → ℝ := fun i => pot (visits a n i) (field s i) c ((i:ℝ)*h)
  have each : ∀ i ∈ range n,
      dropTerm (visits a n (i+1)) (a i) (field s i) -
        offset (visits a n (i+1)) (a i) (field s i) h c =
      (Z (i+1) - Z i) +
        pricedError (visits a n (i+1)) (a i) (s i) (field s i) (((i:ℝ)+1)*h) +
        2*h*dropTerm (visits a n (i+1)) (a i) (field s i) -
        2*h*c*live (visits a n (i+1)) := by
    intro i hi
    dsimp only [Z]
    rw [Nat.cast_succ, add_mul, one_mul, visits_step a (mem_range.mp hi), field]
    exact local_identity _ _ _ _ _ _ _
  have total := sum_congr (s₁ := range n) rfl each
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at total
  have telescope := sum_range_sub Z n
  rw [sum_sub_distrib] at telescope
  rw [telescope] at total
  have last : Z n = 2*c := by
    dsimp only [Z]
    rw [hn]
    simp [visits, visits', pot, slots, pair]
    ring
  have first : Z 0 = c * slots (visits a n 0) - slots (visits a n 0) := by
    dsimp only [Z]
    simp [field, pot, slots, pair]
    ring
  rw [last,first] at total
  unfold offlineSum onlineSum ratio timeError
  linear_combination total

/-- The shifted time coefficients are the same as in the manuscript. -/
theorem time_payoff (x a s t : Row) (u : ℝ) :
    2*u * (dropTerm x a t - defect x a s t) - dropTerm x a t +
      pricedError x a s t u =
    -(1-2*u)*dropTerm x a t +
      (1-4*u)*defectOne x a s t + (2-4*u)*defectTwo x a s t := by
  unfold pricedError defect
  ring

theorem weighted_sum (f : ℕ → ℝ) (hn : (n:ℝ)*h = 1) :
    (∑ i ∈ range n, (1-2*((i:ℝ)+1)*h)*(f (i+1)-f i)) =
    2*h*(∑ i ∈ range n, f (i+1)) - (1+2*h)*f n - (1-2*h)*f 0 := by
  let g : ℕ → ℝ := fun i => (1-2*((i:ℝ)+1)*h)*f i
  have each : ∀ i ∈ range n, (1-2*((i:ℝ)+1)*h)*(f (i+1)-f i) =
      2*h*f (i+1) + (g (i+1)-g i) := by
    intro i _
    simp only [g, Nat.cast_succ]
    ring
  rw [sum_congr rfl each, sum_add_distrib, sum_range_sub, ← mul_sum]
  dsimp only [g]
  rw [Nat.cast_zero]
  linear_combination -2*f n*hn

#print axioms visits_step
#print axioms defect_increment
#print axioms visit_increment
#print axioms second_increment
#print axioms local_identity
#print axioms signed_identity
#print axioms time_payoff
#print axioms weighted_sum
end Prophet58.Discrete

