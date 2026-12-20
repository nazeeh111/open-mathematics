import Direct.ExplainDifference
import Direct.ExplainMean

/-! A bound on every one-bit difference, including an adaptively selected bit. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

variable {I J K : Type} [Fintype I] [DecidableEq I] [Field K]
  {S : Finset I} {p : Finset I → Finset J → K} {i : I}

def mass (p : Finset I → Finset J → K) (S : Finset I) (Z : Finset J) :=
  prob fun X => diff p S Z X ≠ 0

def disagree (p : Finset I → Finset J → K) (S : Finset I) (Z : Finset J) :=
  mean fun Y => prob fun X => diff p S Z X ≠ diff p S Z Y

theorem disagree_pos (p : Finset I → Finset J → K) (S : Finset I) (Z : Finset J) :
    0 ≤ disagree p S Z := by
  rw [← mean_const (I := I) 0]
  exact mean_mono (fun _ => prob_pos _)

/-- If the new difference is nonzero, one of the two fillings
must differ from the given scalar v. -/
theorem change (hi : i ∉ S) (Z : Finset J) (v : K) :
    mass p (insert i S) Z ≤ 2 * prob (fun X => diff p S Z X ≠ v) := by
  let C := univ.filter (fun X => diff p (insert i S) Z X ≠ 0)
  let E := univ.filter (fun X => diff p S Z X ≠ v)
  have le : C.card ≤ E.card * 2^({i} : Finset I).card := by
    apply refill
    intro X hx
    let B := X.erase i
    have nz : diff p (insert i S) Z B ≠ 0 := by
      have eq : diff p (insert i S) Z B = diff p (insert i S) Z X := by
        by_cases h : i ∈ X
        · have a := diff_in (p := p) (mem_insert_self i S) B Z
          rw [show insert i B = X from insert_erase h] at a
          exact a.symm
        simp [B,erase_eq_of_not_mem h]
      rw [eq]
      exact (mem_filter.mp hx).2
    have off : i ∉ B := not_mem_erase _ _
    rw [diff_next hi off,sub_ne_zero] at nz
    by_cases h : diff p S Z B = v
    · refine ⟨insert i B,mem_filter.mpr ⟨mem_univ _,fun q => nz (q.trans h.symm)⟩,?_⟩
      intro j hj
      have ne : j ≠ i := by simpa using hj
      simp [B,ne]
    refine ⟨B,mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩
    intro j hj
    have ne : j ≠ i := by simpa using hj
    simp [B,ne]
  rw [card_singleton,pow_one,mul_comm] at le
  rw [mass,prob_eq,prob_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) (size_pos I).le

theorem change_mass (hi : i ∉ S) (Z : Finset J) :
    mass p (insert i S) Z ≤ 2 * mass p S Z := change hi Z 0

theorem change_disagree (hi : i ∉ S) (Z : Finset J) :
    mass p (insert i S) Z ≤ 2 * disagree p S Z := by
  rw [← mean_const (I := I) (mass p (insert i S) Z),disagree,← mean_scale]
  exact mean_mono fun Y => change hi Z (diff p S Z Y)

end Walk

end Direct.Explain
