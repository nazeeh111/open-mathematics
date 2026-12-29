import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

/-! Bookkeeping on the absolute displacement of the virtual address.
The pathwise unit-step hypothesis is local; no distribution is used here. -/
namespace CubeTree.Pivot
open Finset

def jump (u v : ℕ) : ℕ := if u = v then 0 else 1

def depart (u v : ℕ) : ℕ := if u = 0 ∧ v = 1 then 1 else 0

def outward (u v : ℕ) : ℕ := if u < v ∧ u ≠ 0 then 1 else 0

theorem one {u v : ℕ} (a : u ≤ v+1) (b : v ≤ u+1) :
    jump u v + v = u + 2*depart u v + 2*outward u v := by
  unfold jump depart outward
  split_ifs <;> omega

def count (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, f (a j) (a (j+1))

theorem append (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ) :
    count a f (n+1) = count a f n + f (a n) (a (n+1)) := by
  exact sum_range_succ (fun j => f (a j) (a (j+1))) n

/-- The number of changes is controlled by starts from zero and
exceptional outward steps, including the two endpoint corrections. -/
theorem tally (a : ℕ → ℕ) (n : ℕ)
    (step : ∀ j < n, a j ≤ a (j+1)+1 ∧ a (j+1) ≤ a j+1) :
    count a jump n + a n = a 0 + 2 * count a depart n + 2 * count a outward n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h := ih (fun j hj => step j (by omega))
    have v := one (step n (by omega)).1 (step n (by omega)).2
    rw [append, append, append]
    omega

theorem completions {t u start births away changes finish clean : ℕ}
    (positive : 1024 ≤ t) (few : 1024*u ≤ t)
    (initial : 256*start ≤ t + 256*u + 256)
    (flips : t ≤ 8*changes)
    (exceptional : away ≤ u)
    (identity : changes+finish = start + 2*births + 2*away)
    (discard : births ≤ clean + u + 1) :
    t ≤ 32*clean := by omega

theorem links {t u all good linked : ℕ} (positive : 1024 ≤ t)
    (few : 1024*u ≤ t) (many : t ≤ 32*all)
    (edge : all ≤ good+2) (omitted : good ≤ linked+u+3) :
    t ≤ 128*linked := by omega

/-- Removing one of the nearest two addresses on a side erodes a
central half-band until at most one of its addresses is left. -/
theorem clearBand (a : ℕ → ℕ) (m : ℕ)
    (decrease : ∀ j < m, a (j+1) ≤ a j ∧ (2 ≤ a j → a (j+1) < a j)) :
    a m ≤ 1 ∨ m + a m ≤ a 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h := ih (fun j hj => decrease j (by omega))
    have q := decrease m (by omega)
    omega

end CubeTree.Pivot
