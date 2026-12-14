import Prophet58.Payoff
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
The original experiment is the product probability space on Fin n → ℝ.
The measurable equivalence reads the next observation and reindexes
the remaining independent coordinates.
-/

namespace Prophet58.IID
noncomputable section
open MeasureTheory Function Set

abbrev Word (n : ℕ) := Fin n → ℝ
def draws (L : Law) (n : ℕ) : Measure (Word n) := Measure.pi (fun _ => L.μ)
instance probability (L : Law) (n : ℕ) : IsProbabilityMeasure (draws L n) := by
  unfold draws
  infer_instance

def view (n : ℕ) : Word (n+1) ≃ᵐ ℝ × Word n :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

variable (L : Law) {n : ℕ}

theorem preserves (n : ℕ) :
    MeasurePreserving (view n) (draws L (n+1)) (L.μ.prod (draws L n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => L.μ) 0

def join (x : ℝ) (w : Word n) : Word (n+1) := (view n).symm (x,w)
def first (w : Word (n+1)) : ℝ := (view n w).1
def rest (w : Word (n+1)) : Word n := (view n w).2

theorem split (w : Word (n+1)) : join (first w) (rest w) = w :=
  (view n).symm_apply_apply w

@[simp] theorem head_join (x : ℝ) (w : Word n) : first (join x w) = x := by
  rw [first,join,MeasurableEquiv.apply_symm_apply]

@[simp] theorem rest_join (x : ℝ) (w : Word n) : rest (join x w) = w := by
  rw [rest,join,MeasurableEquiv.apply_symm_apply]

theorem first_meas (n : ℕ) : Measurable (@first n) :=
  measurable_fst.comp (view n).measurable

theorem rest_meas (n : ℕ) : Measurable (@rest n) :=
  measurable_snd.comp (view n).measurable

theorem disintegrate {g : Word (n+1) → ℝ} (hg : Integrable g (draws L (n+1))) :
    (∫ w, g w ∂draws L (n+1)) =
    ∫ x, ∫ w, g (join x w) ∂draws L n ∂L.μ := by
  have h := (preserves L n).symm
  rw [← h.integral_comp' g]
  exact integral_prod _ ((h.integrable_comp hg.aestronglyMeasurable).mpr hg)

theorem abs_first (n : ℕ) :
    Integrable (fun w : Word (n+1) => |first w|) (draws L (n+1)) := by
  have b : Integrable (fun z : ℝ × Word n => |z.1|) (L.μ.prod (draws L n)) := by
    simpa only [mul_one] using L.finite.abs.mul_prod
      (integrable_const (μ := draws L n) (1:ℝ))
  exact ((preserves L n).integrable_comp b.aestronglyMeasurable).mpr b

theorem on_rest {g : Word n → ℝ} (hg : Integrable g (draws L n)) :
    Integrable (fun w : Word (n+1) => g (rest w)) (draws L (n+1)) := by
  have b : Integrable (fun z : ℝ × Word n => g z.2) (L.μ.prod (draws L n)) := by
    simpa only [one_mul] using (integrable_const (μ := L.μ) (1:ℝ)).mul_prod hg
  exact ((preserves L n).integrable_comp b.aestronglyMeasurable).mpr b

def bound : (n : ℕ) → Word n → ℝ
  | 0, _ => 0
  | n+1, w => |first w| + bound n (rest w)

theorem bound_nn (w : Word n) : 0 ≤ bound n w := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (abs_nonneg _) (ih _)

theorem bound_int (n : ℕ) : Integrable (bound n) (draws L n) := by
  induction n with
  | zero => exact integrable_const _
  | succ n ih => exact (abs_first L n).add (on_rest L ih)

/-- All totals obtainable by taking at most k entries of the word,
without any restriction on use of future information. -/
inductive Feasible : {n : ℕ} → Word n → ℕ → ℝ → Prop where
  | empty (w : Word 0) (k : ℕ) : Feasible w k 0
  | stop {n} (w : Word (n+1)) : Feasible w 0 0
  | pass {n k v} {w : Word (n+1)} : Feasible (rest w) (k+1) v → Feasible w (k+1) v
  | take {n k v} {w : Word (n+1)} : Feasible (rest w) k v → Feasible w (k+1) (first w+v)

theorem Feasible.bounded {w : Word n} {k : ℕ} {v : ℝ} (h : Feasible w k v) :
    |v| ≤ bound n w := by
  induction h with
  | empty => simp [bound]
  | stop => rw [abs_zero]; exact bound_nn _
  | pass _ ih => exact ih.trans (le_add_of_nonneg_left (abs_nonneg _))
  | take _ ih => exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem bounded_int {g : Word n → ℝ} {k : ℕ} (hg : Measurable g)
    (feasible : ∀ w, Feasible w k (g w)) : Integrable g (draws L n) :=
  (bound_int L n).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun w =>
    (Real.norm_eq_abs _).le.trans (feasible w).bounded)

end
end Prophet58.IID
