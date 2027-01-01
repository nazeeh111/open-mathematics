import Direct.RepeatPruneMass

/-!
# Deterministic observations on a face

The sample is indexed, so repeated words count with multiplicity. The
same sample can be reused on every face by overwriting the pinned bits.
For an edge the pins are written last, so a pinned direction contributes
zero.
-/

open Finset UniformBarrier
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

variable {I J : Type} [Fintype J]

/-- Mean of a rational statistic on the supplied words. -/
def empirical (W : J → Input I) (g : Input I → ℚ) : ℚ :=
  (∑ a, g (W a)) / Fintype.card J

/-- Estimated error of the constant prediction `b`. -/
def fee (W : J → Input I) (f : Input I → Bool) (F : Face I) (b : Bool) : ℚ :=
  empirical W fun x => disagree (f (write F x)) b

/-- Estimated probability of a change between the two endpoints. -/
def edge [DecidableEq I] (W : J → Input I) (f : Input I → Bool) (F : Face I) (i : I) : ℚ :=
  empirical W fun x => disagree (fixBit (rest f F) i false x) (fixBit (rest f F) i true x)

variable [DecidableEq I] [Fintype I]

/-- Every subcube has empirical probability within `δ` of its uniform
probability. The empty cell is allowed to accommodate inconsistent paths. -/
structure Regular (W : J → Input I) (δ : ℚ) : Prop where
  nonempty : Nonempty J
  cell (C : Finset (Input I)) (S : Finset I) (hc : Cell C S) :
    |empirical W (fun x => if x ∈ C then 1 else 0) -
      avg (fun x => if x ∈ C then 1 else 0)| ≤ δ

theorem regular_id (I : Type) [DecidableEq I] [Fintype I] :
    Regular (fun x : Input I => x) 0 where
  nonempty := inferInstance
  cell _ _ _ := by simp [empirical, avg]

theorem Regular.nonneg {W : J → Input I} {δ : ℚ} (h : Regular W δ) : 0 ≤ δ :=
  (abs_nonneg _).trans (h.cell univ ∅ (by simp [Cell, Agrees]))

end Direct.Fit
