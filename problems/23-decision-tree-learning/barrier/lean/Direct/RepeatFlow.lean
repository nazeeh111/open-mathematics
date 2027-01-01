import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced downward transport on a finite preorder

Each source splits its weight among points below it. A balanced transport
has a decreasing output and uses only edges joining equal output values.
This certificate yields both a quadratic minimum and comparison of outputs
for ordered inputs. No normalization or strict positivity is required.
-/

open Finset
noncomputable section
namespace Direct.Repetition.Flow

variable {X : Type*} [Fintype X]

/-- The amount received at each destination. -/
def marginal (f : X → X → ℝ) (u : X) : ℝ := ∑ s, f s u

/-- The objective penalizes concentration of received mass. -/
def energy (f : X → X → ℝ) : ℝ := ∑ u, marginal f u ^ 2

variable [Preorder X]

/-- A downward transport spends exactly the prescribed weight at every source. -/
structure Transport (w : X → ℝ) (f : X → X → ℝ) : Prop where
  nonneg : ∀ s u, 0 ≤ f s u
  down : ∀ {s u}, 0 < f s u → u ≤ s
  row : ∀ s, ∑ u, f s u = w s

/-- The two properties of a balanced transport used in the comparison argument. -/
structure Balanced (w : X → ℝ) (f : X → X → ℝ) : Prop extends Transport w f where
  antitone : Antitone (marginal f)
  level : ∀ {s u}, 0 < f s u → marginal f u = marginal f s

variable {w w' : X → ℝ} {f g : X → X → ℝ}

theorem Transport.marginal_nonneg (hf : Transport w f) (u : X) :
    0 ≤ marginal f u := sum_nonneg fun s _ => hf.nonneg s u

theorem Transport.le_weight (hf : Transport w f) (s u : X) : f s u ≤ w s := by
  rw [← hf.row s]
  exact single_le_sum (fun v _ => hf.nonneg s v) (mem_univ u)

theorem Transport.weight_nonneg (hf : Transport w f) (s : X) : 0 ≤ w s :=
  (hf.nonneg s s).trans (hf.le_weight s s)

theorem Transport.total (hf : Transport w f) : ∑ u, marginal f u = ∑ s, w s := by
  unfold marginal
  rw [sum_comm]
  exact sum_congr rfl fun s _ => hf.row s

/-- Compare two test functions by checking only edges of positive mass. -/
theorem Transport.weighted_le (hf : Transport w f) (a b : X → ℝ)
    (h : ∀ s u, 0 < f s u → a u ≤ b s) :
    ∑ u, marginal f u * a u ≤ ∑ s, w s * b s := by
  simp only [marginal, ← hf.row, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun s _ => sum_le_sum fun u _ => ?_
  rcases (hf.nonneg s u).eq_or_lt with e | hp
  · rw [← e, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h s u hp) hp.le

theorem Transport.le_weighted (hf : Transport w f) (a b : X → ℝ)
    (h : ∀ s u, 0 < f s u → b s ≤ a u) :
    ∑ s, w s * b s ≤ ∑ u, marginal f u * a u := by
  have hh := hf.weighted_le (fun u => -a u) (fun s => -b s)
    (fun s u hp => neg_le_neg (h s u hp))
  simpa only [mul_neg, sum_neg_distrib, neg_le_neg_iff] using hh

/-- Averaging a function of the balanced output gives the same value
whether the averaging weights are the input or the output. -/
theorem Balanced.weighted_eq (hf : Balanced w f) (p : ℝ → ℝ) :
    ∑ u, marginal f u * p (marginal f u) = ∑ s, w s * p (marginal f s) := by
  let a (u : X) := p (marginal f u)
  exact le_antisymm
    (hf.toTransport.weighted_le a a fun _ _ h => (congrArg p (hf.level h)).le)
    (hf.toTransport.le_weighted a a fun _ _ h => (congrArg p (hf.level h)).ge)

/-- The squared distance to the balanced output is charged to excess energy. -/
theorem Balanced.energy_gap (hf : Balanced w f) (hg : Transport w g) :
    energy f + ∑ u, (marginal g u - marginal f u) ^ 2 ≤ energy g := by
  have h : energy f ≤ ∑ u, marginal g u * marginal f u := by
    unfold energy
    simp only [sq]
    rw [hf.weighted_eq (fun x => x)]
    exact hg.le_weighted _ _ fun _ _ hp => hf.antitone (hg.down hp)
  calc
    _ ≤ energy f + ∑ u, (marginal g u - marginal f u) ^ 2 +
        2 * ((∑ u, marginal g u * marginal f u) - energy f) :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
    _ = energy g := by
      unfold energy
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring

theorem Balanced.minimal (hf : Balanced w f) (hg : Transport w g) :
    energy f ≤ energy g :=
  (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans (hf.energy_gap hg)

/-- The first transport can enter the strict excess set only from within.
The second can leave a source in that set only for another point of the set.
Comparing their masses there rules out any strict excess. -/
theorem Balanced.marginal_mono (hf : Balanced w f) (hg : Balanced w' g) (h : w ≤ w') :
    marginal f ≤ marginal g := by
  let p (u : X) : ℝ := if marginal g u < marginal f u then 1 else 0
  have hp (u : X) : 0 ≤ p u := by unfold p; split <;> simp
  have hin : ∑ u, marginal f u * p u ≤ ∑ s, w s * p s := by
    apply hf.toTransport.weighted_le
    intro s u hu
    by_cases h' : marginal g u < marginal f u
    · have hs := (lt_of_le_of_lt (hg.antitone (hf.down hu)) h').trans_eq (hf.level hu)
      simp [p, h', hs]
    · simpa only [p, if_neg h'] using hp s
  have hout : ∑ s, w' s * p s ≤ ∑ u, marginal g u * p u := by
    apply hg.toTransport.le_weighted
    intro s u hu
    by_cases h' : marginal g s < marginal f s
    · have hu' := (hg.level hu).trans_lt (lt_of_lt_of_le h' (hf.antitone (hg.down hu)))
      simp [p, h', hu']
    · simpa only [p, if_neg h'] using hp u
  have hmid : ∑ s, w s * p s ≤ ∑ s, w' s * p s :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h s) (hp s)
  intro x
  by_contra! hx
  apply not_lt_of_ge (hin.trans (hmid.trans hout))
  refine sum_lt_sum ?_ ⟨x, mem_univ _, by simp [p, hx]⟩
  intro u _
  by_cases hu : marginal g u < marginal f u
  · simpa [p, hu] using hu.le
  · simp [p, hu]

/-- Different ways of splitting the same input give the same balanced output. -/
theorem Balanced.unique (hf : Balanced w f) (hg : Balanced w g) :
    marginal f = marginal g :=
  le_antisymm (hf.marginal_mono hg le_rfl) (hg.marginal_mono hf le_rfl)

end Direct.Repetition.Flow
