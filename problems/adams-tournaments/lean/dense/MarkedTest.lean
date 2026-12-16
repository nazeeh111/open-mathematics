import Marked
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
The endpoint comparison and two strict bounds used in the census.
-/
open OMA.S_opg_adams_conjecture
namespace Adam.Marked
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ} (T : V n → V n → Prop) (x y : V n)

def shortcuts : Finset (V n) := univ.filter (fun i => T x i ∧ ¬ T y i ∧ i ≠ y)
def returns : Finset (V n) := univ.filter (fun i => T y i ∧ ¬ T x i)
def outs (v : V n) : Finset (V n) := univ.filter (T v)

theorem endpoint_zero : weight T x y y = 0 := by
  apply sum_eq_zero
  intro l hl
  obtain ⟨h, _, _, _, hy⟩ := (in_interior T x y l).mp hl
  have a : l.headD x ≠ y := by
    rintro rfl
    cases l with
    | nil => contradiction
    | cons => exact hy (by simp)
  have c : l.getLastD x ≠ y := by
    intro e
    have hlast : l.getLast? = some (l.getLastD x) := by
      obtain ⟨v,hv⟩ : ∃ v, l.getLast? = some v := by
        cases hv : l.getLast? with
        | none => simp_all
        | some v => exact ⟨v, rfl⟩
      simp [hv]
    exact hy (List.mem_of_getLast? (e ▸ hlast))
  simp only [if_neg a, if_neg c, add_zero]

theorem weight_pos (i : V n) (hi : i ≠ x) (hj : i ≠ y) :
    1 ≤ weight T x y i := by
  have sing : [i] ∈ interior T x y := by
    rw [in_interior]
    simp [Ne.symm hi, Ne.symm hj]
  unfold weight
  refine le_trans ?_ (single_le_sum ?_ sing)
  · simp
  · intro l _
    unfold bit
    split_ifs <;> decide

theorem shortcut_formula
    (hirr : ∀ i, ¬ T i i) (ht : ∀ i j, i ≠ j → (T i j ↔ ¬ T j i)) (hxy : T x y) :
    ((cycles (reverse T x y)).ncard : ℤ) - (cycles T).ncard =
      (∑ i ∈ shortcuts T x y, weight T x y i) -
      ∑ i ∈ returns T x y, weight T x y i := by
  rw [marked_formula T x y hirr ht hxy, shortcuts, returns, sum_filter, sum_filter,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i = y
  · subst i
    simp [endpoint_zero]
  · by_cases a : T x i <;> by_cases c : T y i <;> simp [bit,a,c,h]

theorem return_count (hxy : T x y) (hy : ¬ T y y)
    (deg : (outs T x).card ≤ (outs T y).card) :
    (shortcuts T x y).card + 1 ≤ (returns T x y).card := by
  have h1 : outs T x \ outs T y = insert y (shortcuts T x y) := by
    ext i
    by_cases h : i = y
    · subst i
      simp [hxy,hy,outs]
    · simp [h,outs,shortcuts]
  have h2 : outs T y \ outs T x = returns T x y := by
    ext i
    simp [outs,returns]
  have h3 : y ∉ shortcuts T x y := by simp [shortcuts]
  have p := card_sdiff_add_card_inter (outs T x) (outs T y)
  have q := card_sdiff_add_card_inter (outs T y) (outs T x)
  rw [h1,card_insert_of_notMem h3] at p
  rw [h2,inter_comm] at q
  omega

theorem quick_test
    (hirr : ∀ i, ¬ T i i) (ht : ∀ i j, i ≠ j → (T i j ↔ ¬ T j i)) (hxy : T x y)
    (deg : (outs T x).card ≤ (outs T y).card)
    (a b : ℤ) (hb : 0 < b)
    (upper : ∀ i ∈ shortcuts T x y, weight T x y i ≤ a)
    (lower : ∀ i ∈ returns T x y, b ≤ weight T x y i)
    (test : ((shortcuts T x y).card ≤ 1 ∧ a < 2*b) ∨
      ((shortcuts T x y).card ≤ 2 ∧ 2*a < 3*b)) :
    (cycles (reverse T x y)).ncard < (cycles T).ncard := by
  have s := Finset.sum_le_sum upper
  have r := Finset.sum_le_sum lower
  simp only [sum_const, nsmul_eq_mul] at s r
  have ct := return_count T x y hxy (hirr y) deg
  have bd : ((shortcuts T x y).card : ℤ) + 1 ≤ (returns T x y).card := by omega
  have v := mul_le_mul_of_nonneg_right bd hb.le
  have hm : ((shortcuts T x y).card : ℤ)*a < (returns T x y).card*b := by
    have tr : (shortcuts T x y).card = 0 ∨ (shortcuts T x y).card = 1 ∨
        (shortcuts T x y).card = 2 := by omega
    rcases tr with h | h | h <;> rw [h] at v ⊢ <;> norm_num at v ⊢ <;> omega
  have delta := shortcut_formula T x y hirr ht hxy
  omega

end
end Adam.Marked
