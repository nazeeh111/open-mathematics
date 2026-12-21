import Direct.CompareFilter

/-! From simultaneous estimation bounds to a tree of at most the comparator size within the finite error budget. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def sampleOK (t : DT I) (k : ℕ) (r : ℚ)
    (mass : I → Pattern I → ℚ) := ∀ j, ∀ B : Pattern I, B.card ≤ k →
      (∀ b, (j,b) ∉ B) → |mass j B - ((active t j B).card : ℚ)| ≤ r

def trial (k M : ℕ) (r threshold : ℚ)
    (mass : I → Pattern I → ℚ)
    (side : I → Pattern I → I × Bool → ℚ) :=
  offered k M (fun j B => threshold ≤ mass j B) (fun j => chooseSide j r (side j))

/-- A finite strong approximation theorem for screened empirical
statistics in units of cube counts. It does not require a monotonicity
assumption when the input statistics already estimate edge counts. -/
theorem synthesis {k M K h : ℕ} {r threshold : ℚ} (t : DT I)
    (clean : feasible (fun _ => True) ∅ t) (mult : ∀ j, uses j t ≤ k+1)
    (mass : I → Pattern I → ℚ) (side : I → Pattern I → I × Bool → ℚ)
    (meas : sampleOK t k r mass) (evt : ∀ j, closeTo t j r (side j))
    (pos : 0 < M) (margin : M + (Fintype.card I*2)*h ≤ K+1)
    (tol : 2*r < (h:ℚ)+1) (trigger : threshold + r ≤ (K:ℚ)+1) :
    ∃ u : DT I, feasible (trial k M r threshold mass side) ∅ u ∧
      u.leaves ≤ t.leaves ∧ 2 * errors ∅ t u + K ≤ t.leaves * K := by
  let D := trial k M r threshold mass side
  have down : downward D := smaller _ _ _ _
  have cover : ∀ j, ∀ P ∈ prefixes j t, K < (active t j P).card → D P := by
    intro j P a big
    refine exposed pos margin (mult j) ?_ (screen tol (evt j)) a big
    intro B len free high
    have u := (abs_le.mp (meas j B len free)).1
    have zz : (K:ℚ)+1 ≤ ((active t j B).card : ℚ) := by
      have b : K + 1 ≤ (active t j B).card := high
      exact_mod_cast b
    change threshold ≤ mass j B
    linarith
  exact prune_to down t (cover_all cover t (root t) clean)

end Direct.Compare
