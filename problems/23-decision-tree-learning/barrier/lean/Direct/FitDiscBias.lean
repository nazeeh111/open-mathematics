import Direct.FitDiscBase

/-!
# Small parity bias gives subcube discrepancy

A pin to a bit b multiplies a statistic by half of one plus the
coordinate sign times the sign of b. Thus a parity restricted to a
subcube is a signed average of two parities on a larger subcube.
The discrepancy bound survives each pin without a factor depending
on the number of coordinates.
-/

open Finset UniformBarrier
open scoped Classical
namespace Direct.Fit
open Repetition.Prune Repetition.Pivot

variable {I J : Type}

/-- The sign is positive for an even number of true bits in `T`. -/
def parity (T : Finset I) (x : Input I) : ℚ :=
  ∏ i ∈ T, if x i then -1 else 1

variable [DecidableEq I]

private theorem parity_insert {i : I} {T : Finset I} (fresh : i ∉ T) (x : Input I) :
    parity (insert i T) x = (if x i then -1 else 1) * parity T x :=
  prod_insert fresh

variable [Fintype I]

theorem avg_parity {T : Finset I} (ne : T.Nonempty) : avg (parity T) = 0 := by
  obtain ⟨i, hi⟩ := ne
  have pair (x : Input I) :
      parity T (endpoint i false x) + parity T (endpoint i true x) = 0 := by
    have same : parity (T.erase i) (endpoint i false x) =
        parity (T.erase i) (endpoint i true x) := by
      apply prod_congr rfl
      intro j hj
      simp [endpoint, (mem_erase.mp hj).1]
    have absent : i ∉ T.erase i := by simp
    rw [← insert_erase hi, parity_insert absent, parity_insert absent, same]
    simp [endpoint]
  have e := avg_split (parity T) i
  rw [← avg_add] at e
  simp only [pair] at e
  rw [show avg (fun _ : Input I => (0 : ℚ)) = 0 by simp [avg]] at e
  linarith only [e]

variable [Fintype J] {W : J → Input I} {δ : ℚ}

private theorem half_bound {g l r : Input I → ℚ} (c : ℚ) (unit : |c| = 1)
    (split : ∀ x, 2 * g x = l x + c * r x)
    (hl : |empirical W l - avg l| ≤ δ) (hr : |empirical W r - avg r| ≤ δ) :
    |empirical W g - avg g| ≤ δ := by
  have lin {K : Type} [Fintype K] (Y : K → Input I) :
      2 * empirical Y g = empirical Y l + c * empirical Y r := by
    unfold empirical
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
    exact congrArg (· / (Fintype.card K : ℚ)) (sum_congr rfl fun _ _ => split _)
  have full : 2 * avg g = avg l + c * avg r := lin (fun x : Input I => x)
  have eq : 2 * (empirical W g - avg g) =
      (empirical W l - avg l) + c * (empirical W r - avg r) := by
    rw [mul_sub, lin, full]
    ring
  have bound : |2 * (empirical W g - avg g)| ≤ δ + δ := by
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul, unit, one_mul]
    exact add_le_add hl hr
  rw [abs_mul, abs_of_pos (by decide : (0 : ℚ) < 2)] at bound
  linarith only [bound]

private noncomputable def marked (S T : Finset I) (z x : Input I) : ℚ :=
  if Agrees S x z then parity T x else 0

/-- Bound a parity on the free coordinates times a subcube indicator. -/
private theorem marked_bound [Nonempty J] (d : 0 ≤ δ)
    (bias : ∀ T : Finset I, T.Nonempty → |empirical W (parity T)| ≤ δ)
    (S T : Finset I) (z : Input I) (dis : Disjoint S T) :
    |empirical W (marked S T z) - avg (marked S T z)| ≤ δ := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    have back : marked ∅ T z = parity T := by
      funext x
      simp [marked, Agrees]
    rw [back]
    rcases T.eq_empty_or_nonempty with rfl | ne
    · have pos : (0 : ℚ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
      simpa [parity, empirical, avg, pos.ne', (volume_pos I).ne'] using d
    · rw [avg_parity ne, sub_zero]
      exact bias T ne
  | @insert i S fresh ih =>
    rw [disjoint_insert_left] at dis
    have next : Disjoint S (insert i T) := disjoint_insert_right.mpr ⟨fresh, dis.2⟩
    refine half_bound (if z i then -1 else 1) (by cases z i <;> simp)
      ?_ (ih T dis.2) (ih _ next)
    intro x
    have pins : Agrees (insert i S) x z ↔ x i = z i ∧ Agrees S x z := by simp [Agrees]
    by_cases fits : Agrees S x z
    · cases hx : x i <;> cases hz : z i <;>
        simp [marked, pins, fits, parity_insert dis.1, hx, hz, two_mul]
    · simp [marked, pins, fits]

/-- A uniform bound on every nonconstant parity suffices for every
subcube, including the empty cell and the whole cube. -/
theorem regular_of_parity [Nonempty J] (d : 0 ≤ δ)
    (bias : ∀ T : Finset I, T.Nonempty → |empirical W (parity T)| ≤ δ) :
    Regular W δ where
  nonempty := inferInstance
  cell C S hc := by
    rcases C.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simpa [empirical, avg] using d
    have eq : (fun x => if x ∈ C then (1 : ℚ) else 0) = marked S ∅ z := by
      funext x
      simp [marked, parity, hc z hz x]
    rw [eq]
    exact marked_bound d bias S ∅ z (disjoint_empty_right _)

end Direct.Fit
