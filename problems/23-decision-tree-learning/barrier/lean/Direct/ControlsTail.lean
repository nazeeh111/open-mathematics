import Direct.ControlsClear

/-!
# An exponential bound with no randomness assumptions on the changes

For a uniformly counted baseline grid we weight every missed set by two.
Clearing a single row on S leaves all factors from other, disjoint sets
unchanged. No auxiliary randomness and no independence of the repaired
array are needed.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Controls
set_option maxHeartbeats 700000

variable {I J : Type} [Fintype J] {w t b : ℕ}

def charges (F : Finset (Finset I)) (w : ℕ) (Z : Grid J I) : ℕ :=
  ∏ S ∈ F, if Many Z w S then 1 else 2

theorem charges_eq (F : Finset (Finset I)) (w : ℕ) (Z : Grid J I) :
    charges F w Z = 2^(F.filter (fun S => ¬ Many Z w S)).card := by
  induction F using Finset.induction_on with
  | empty => simp [charges]
  | @insert S F fresh ih =>
    unfold charges at *
    by_cases h : Many Z w S
    · rw [prod_insert fresh,if_pos h,one_mul,ih,filter_insert,if_neg (not_not.mpr h)]
    · have f : S ∉ filter (fun S => ¬Many Z w S) F := by simp [fresh]
      rw [prod_insert fresh,if_neg h,ih,filter_insert,if_pos h,card_insert_of_not_mem f,
        pow_succ,Nat.mul_comm]

theorem charges_outside (F : Finset (Finset I)) (w : ℕ) (Z : Grid J I)
    (S : Finset I) (sep : ∀ T ∈ F, Disjoint S T) (j : J) :
    charges F w (clear Z j S) = charges F w Z := by
  apply prod_congr rfl
  intro T hT
  have same : Many (clear Z j S) w T ↔ Many Z w T := by
    simp only [Many,unchanged Z j _ (sep T hT)]
  simp only [same]

variable [Fintype I]

theorem next_charge (rows : 2 * ((w+1) * 2^w) ≤ Fintype.card J)
    {S : Finset I} (width : S.card ≤ w) {F : Finset (Finset I)} (fresh : S ∉ F)
    (sep : ∀ T ∈ F, Disjoint S T) :
    2 * (∑ Z : Grid J I, charges (insert S F) w Z) ≤
      3 * (∑ Z : Grid J I, charges F w Z) := by
  let a := fun Z : Grid J I => charges F w Z
  let B := ∑ Z : Grid J I, if Many Z w S then 0 else a Z
  have lo : 2 * ((w+1) * 2^S.card) ≤ Fintype.card J :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) width))) rows
  have hc : B * Fintype.card J ≤ (∑ Z, a Z) * ((w+1)*2^S.card) :=
    clear_charge S w a (fun Z j => charges_outside F w Z S sep j)
  have half : 2*B ≤ ∑ Z, a Z := by
    apply Nat.le_of_mul_le_mul_left (c:=(w+1)*2^S.card) _ (Nat.mul_pos (Nat.succ_pos w) (Nat.pow_pos (by decide)))
    calc
      _ = B * (2*((w+1)*2^S.card)) := by ring
      _ ≤ B * Fintype.card J := Nat.mul_le_mul_left B lo
      _ ≤ _ := hc.trans_eq (Nat.mul_comm _ _)
  have expand : (∑ Z : Grid J I, charges (insert S F) w Z) = (∑ Z, a Z) + B := by
    dsimp only [B]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro Z _
    unfold a charges
    rw [prod_insert fresh]
    by_cases h : Many Z w S
    · rw [if_pos h,if_pos h,one_mul,Nat.add_zero]
    rw [if_neg h,if_neg h,two_mul]
  rw [expand]
  change 2*((∑ Z, a Z)+B) ≤ 3*(∑ Z, a Z)
  omega

theorem sum_charges (rows : 2 * ((w+1) * 2^w) ≤ Fintype.card J)
    {f : Finset I → Prop} {P : Finset I} {F : Finset (Finset I)}
    (ok : Packing f w P F) :
    2^F.card * (∑ Z : Grid J I, charges F w Z) ≤
      3^F.card * Fintype.card (Grid J I) := by
  induction F using Finset.induction_on with
  | empty => simp [charges]
  | @insert S F fresh ih =>
    have sub : F ⊆ insert S F := subset_insert _ _
    have good : Packing f w P F :=
      ⟨fun T h => ok.1 T (sub h),fun T h U g => ok.2 T (sub h) U (sub g)⟩
    have sep (T) (h : T ∈ F) : Disjoint S T :=
      ok.2 S (mem_insert_self _ _) T (sub h) (by rintro rfl; exact fresh h)
    have step := next_charge rows (ok.1 S (mem_insert_self _ _)).2.1 fresh sep
    rw [card_insert_of_not_mem fresh,pow_succ,pow_succ,mul_assoc]
    calc
      _ ≤ 2^F.card * (3 * (∑ Z : Grid J I, charges F w Z)) :=
        Nat.mul_le_mul_left _ step
      _ = 3*(2^F.card * (∑ Z : Grid J I, charges F w Z)) := by ring
      _ ≤ 3*(3^F.card * Fintype.card (Grid J I)) :=
        Nat.mul_le_mul_left 3 (ih good)
      _ = _ := by ring

/-- All possible baseline arrays for which some repairs lead to acceptance
and at most b distinct columns have two or more changes. -/
def repairable (J : Type) [Fintype J] (f : Finset I → Prop) (b : ℕ) :
    Finset (Grid J I) :=
  univ.filter (fun Z => ∃ Y : Grid J I, (∀ j, f (Y j)) ∧ (changedColumns Z Y).card ≤ b)

theorem array_bound {f : Finset I → Prop} (inc : Monotone f) (short : Short f w)
    (pos : ∃ Z, f Z) (small : 2^(w*t) * (positives f).card < 2^Fintype.card I)
    (rows : 2*((w+1)*2^w) ≤ Fintype.card J) (b : ℕ) :
    4^t * (repairable J f b).card ≤ 2^b * 3^t * Fintype.card (Grid J I) := by
  obtain ⟨F,hF,packed,bound⟩ := rare_rows (J:=J) inc short pos small
  have entry (Z : Grid J I) (hZ : Z ∈ repairable J f b) :
      2^t ≤ 2^b * charges F w Z := by
    obtain ⟨Y,y,lim⟩ := (mem_filter.mp hZ).2
    have c := (bound Z Y y).trans lim
    have all : F ⊆ F.filter (Many Z w) ∪ F.filter (fun S => ¬ Many Z w S) := by
      intro S h
      by_cases d : Many Z w S <;> simp [d,h]
    have tot := (card_le_card all).trans (card_union_le _ _)
    rw [charges_eq,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have lo : (repairable J f b).card * 2^t ≤
      2^b * (∑ Z : Grid J I, charges F w Z) := by
    calc
      _ = ∑ _Z ∈ repairable J f b, 2^t := by simp
      _ ≤ ∑ Z ∈ repairable J f b, 2^b * charges F w Z := sum_le_sum entry
      _ ≤ ∑ Z : Grid J I, 2^b * charges F w Z := sum_le_sum_of_subset (subset_univ _)
      _ = _ := (mul_sum _ _ _).symm
  have hi := sum_charges rows packed
  rw [hF] at hi
  calc
    _ = 2^t * ((repairable J f b).card * 2^t) := by
      rw [show (4:ℕ) = 2*2 from rfl,mul_pow]
      ring
    _ ≤ 2^t * (2^b * (∑ Z : Grid J I, charges F w Z)) :=
      Nat.mul_le_mul_left _ lo
    _ = 2^b * (2^t * (∑ Z : Grid J I, charges F w Z)) := by ring
    _ ≤ 2^b * (3^t * Fintype.card (Grid J I)) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

end Direct.Controls
