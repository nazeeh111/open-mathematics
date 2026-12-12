import GTZ.Normalize
import GTZ.Intervals
import GTZ.Local
import GTZ.Weights

/-!
A conditional assembly of the reduction and the exact local certificates.
The definition `Cover` below describes the geometric input proved externally.
No assertion of that proposition is imported as a theorem.
-/
noncomputable section
namespace GTZ
open Matrix

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem patternA : Pattern refA := by decide +kernel
theorem patternB : Pattern refB := by decide +kernel
theorem patternC : Pattern refC := by decide +kernel

def Model (r : IVec) : Prop := r = refA ∨ r = refB ∨ r = refC

theorem support_info {r : IVec} (h : Model r) :
    Pattern r ∧ KernelOnSupport r ∧ ∃ P N : Table, Checked r P 1 ∧ Checked r N (-1) :=
  h.elim (fun e => e.symm ▸
    (show Pattern refA ∧ KernelOnSupport refA ∧
      ∃ P N : Table, Checked refA P 1 ∧ Checked refA N (-1) from
      ⟨patternA, zerosA, plusA, minusA, plusA_ok, minusA_ok⟩))
    (fun h' => h'.elim (fun e => e.symm ▸
      (show Pattern refB ∧ KernelOnSupport refB ∧
        ∃ P N : Table, Checked refB P 1 ∧ Checked refB N (-1) from
        ⟨patternB, zerosB, plusB, minusB, plusB_ok, minusB_ok⟩))
      (fun e => e.symm ▸
        (show Pattern refC ∧ KernelOnSupport refC ∧
          ∃ P N : Table, Checked refC P 1 ∧ Checked refC N (-1) from
          ⟨patternC, zerosC, plusC, minusC, plusC_ok, minusC_ok⟩)))

/-- The local conclusion for exactly the three signed cofactor charts, with the
64 one-sided bounds (two for each active coordinate other than the top) checked. -/
theorem force_model {p : Vector20} {r : IVec}
    (hm : Model r) (hc : Coordinates p) (hr : Region r p) :
    ∀ i, p i ^ 2 = (r i : ℝ) / 576 :=
  have hs := support_info hm
  hs.2.2.elim fun _ hp => hp.elim fun _ h =>
    local_rigidity hs.1 h.1 h.2 hc.laws hr

theorem score_zero {p : Vector20} {r : IVec}
    (hm : Model r) (hc : Coordinates p) (hr : Region r p)
    (i : Index) (hi : r i ≠ 0) :
    scoreAt (fun j => p j ^ 2) i = 0 :=
  have hz := (support_info hm).2.1 i hi
  have he := force_model hm hc hr
  calc
    _ = ∑ j, (entry i j : ℝ) * ((r j : ℝ) / 576) :=
      Finset.sum_congr rfl fun j _ => congrArg (fun v : ℝ => (entry i j : ℝ) * v) (he j)
    _ = ((∑ j, entry i j * r j : ℤ) : ℝ) / 576 := by
      simp only [Int.cast_sum, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ = 0 := by rw [hz, Int.cast_zero, zero_div]

/-- The output required from the geometric case reduction. In the paper,
p is the ordered list of signed coordinates, after permutations and possible
transposition. These operations preserve the top score. -/
def Cover : Prop :=
  ∀ (π : Split) (X : Mat), Within (graph π X) → Passes (graph π X) →
    ∃ p : Vector20, Coordinates p ∧ scoreAt (fun j => p j ^ 2) 0 = score 1 X ∧
      ∃ r : IVec, Model r ∧ Region r p

theorem chart_test_of_cover (h : Cover) : ChartTest :=
  fun π X hw ha =>
    (h π X hw ha).elim fun p hp =>
      hp.2.2.elim fun r hr =>
        have h0 : r 0 ≠ 0 := ne_of_eq_of_ne (support_info hr.1).1.1 (by decide)
        (score_zero hr.1 hp.1 hr.2 0 h0).ge.trans hp.2.1.le

/-- Conditional on the externally checked cover. -/
theorem bound_of_cover (h : Cover) (U : Rows) (hU : Uᵀ * U = 1) :
    Bound U :=
  of_chart_test (chart_test_of_cover h) U hU

end GTZ
