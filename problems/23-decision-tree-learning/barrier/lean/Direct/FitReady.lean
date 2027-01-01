import Direct.FitLearn
import Direct.FitChoices

/-!
# Uniform accuracy from membership queries

This is a finite statement for the choices of the paper. L, u and
t are integers. The number of rounds, cutoffs, face and cell budgets
are computed. Every invocation uses the same query centers.
-/

open Finset UniformBarrier
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

variable {I J : Type} [LinearOrder I] [Fintype I] [Fintype J]
    {s L u t : ℕ} {ε : ℚ} {W : J → Input I}

/-- The output program uses neither the comparison tree nor a list
of distinguished coordinate names. -/
def program (s L u t : ℕ) (W : J → Input I) (f : Input I → Bool) : DT I :=
  learn (plan s L u t) W (passes u t) f

theorem program_spec (hs : 1 ≤ s) (hl : 2*(s:ℚ) ≤ 2^L) (hu : 2 ≤ ε * 2^u)
    (ht : 1 ≤ t) (tu : t ≤ u) (reg : Regular W (bias (plan s L u t)))
    (T : DT I) (size : T.leaves ≤ s) :
    let r := passes u t
    let p := plan s L u t
    let o := program s L u t W T.run
    Fresh o blank ∧ depth o ≤ r*(L+u+12) ∧ o.leaves ≤ s^r ∧
    ((univ.filter fun x => T.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤ ε ∧
    (∑ j ∈ range r, (learn p W j T.run).leaves) ≤ r * s^r ∧
    ∀ F, entries p W (rest T.run F) ≤ bound (Fintype.card I) L u t * s := by
  have v := plan_valid hs hl ht u
  exact learned v reg (bias_valid v).2 (plan_dimensions hs hl tu)
    (passes u t) (goal_error s L hu ht) T size

/-- One explicit family of legal centers is the whole cube.
The field construction gives a much smaller alternative. -/
theorem exact_centers (I : Type) [LinearOrder I] [Fintype I]
    (hs : 1 ≤ s) (hl : 2*(s:ℚ) ≤ 2^L) (ht : 1 ≤ t) (u : ℕ) :
    Regular (fun x : Input I => x) (bias (plan s L u t)) where
  nonempty := inferInstance
  cell C S h := ((regular_id I).cell C S h).trans (bias_valid (plan_valid hs hl ht u)).1.le

end Direct.Fit
