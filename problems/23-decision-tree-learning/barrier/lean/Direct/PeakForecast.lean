import Direct.BandPrice

/-! Adaptive forecasts on the finite cube, with stopping at arbitrary histories. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

namespace Forecast
variable {I : Type} [DecidableEq I]

def reverseAt (i : I) (x : Input I) : Input I :=
  fun j => if j = i then !(x i) else x j

theorem twice (i : I) : Function.Involutive (reverseAt i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [h,reverseAt]

def character (A : Finset I) (x : Input I) :=
  ∏ i ∈ A, if x i then (-1:ℤ) else 1

theorem reverses {A : Finset I} {i : I} (hi : i ∈ A) (x : Input I) :
    character A (reverseAt i x) = -character A x := by
  unfold character
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j => if x j then (-1:ℤ) else 1) hi]
  have eq : (∏ j ∈ A.erase i, if reverseAt i x j then (-1:ℤ) else 1) =
      ∏ j ∈ A.erase i, if x j then (-1:ℤ) else 1 :=
    prod_congr rfl fun j h => by simp [reverseAt,(mem_erase.mp h).1]
  rw [eq]
  cases a : x i <;> simp [reverseAt,a]

omit [DecidableEq I] in
theorem two_signs (A : Finset I) (x : Input I) :
    character A x = 1 ∨ character A x = -1 := by
  classical
  unfold character
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [prod_insert hi]
    rcases ih with h | h <;> rw [h] <;> cases x i <;> norm_num

variable {Ω : Type} {C : Finset Ω} {F J : Ω → ℕ}

omit [DecidableEq I] in
theorem divided (C : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    (C.filter P).card + (C.filter fun x => ¬P x).card = C.card := by
  simpa using sum_filter_add_sum_filter_not C P (fun _ => 1 : Ω → ℕ)

theorem halves (C : Finset (Input I)) (A : Finset I) (i : I) (y : ℤ)
    (sy : y = 1 ∨ y = -1) (hi : i ∈ A)
    (free : ∀ x ∈ C, reverseAt i x ∈ C) :
    (C.filter fun x => character A x = y).card =
    (C.filter fun x => ¬ character A x = y).card := by
  have inv := twice i
  have opp (x : Input I) : character A (reverseAt i x) = y ↔ ¬ character A x = y := by
    rw [reverses hi]
    have h := two_signs A x
    omega
  apply le_antisymm
  · apply card_le_card_of_injOn (reverseAt i) _ inv.injective.injOn
    intro x hx
    obtain ⟨m,g⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨free x m,fun b => (opp x).mp b g⟩
  apply card_le_card_of_injOn (reverseAt i) _ inv.injective.injOn
  intro x hx
  obtain ⟨m,g⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨free x m,(opp x).mpr g⟩

/-- The two functions count all forecasts and misses on the remaining history.
The branches may be stopped independently. Ordinary observations need no
balance. A prediction requires equally large children of the current cell. -/
inductive Process (Ω : Type) : Finset Ω → (Ω → ℕ) → (Ω → ℕ) → Prop
  | stop (C : Finset Ω) : Process Ω C (fun _ => 0) (fun _ => 0)
  | split {C : Finset Ω} (P : Ω → Prop) [DecidablePred P]
      (b : Bool) {f g j k : Ω → ℕ}
      (fair : b = true → (C.filter P).card = (C.filter fun x => ¬P x).card)
      (yes : Process Ω (C.filter P) f j) (no : Process Ω (C.filter fun x => ¬P x) g k) :
      Process Ω C (fun x => (if P x then f x else g x) + b.toNat)
        (fun x => if P x then j x else k x + b.toNat)

theorem parity {C : Finset (Input I)} (A : Finset I) (i : I) (y : ℤ)
    (sy : y = 1 ∨ y = -1) (hi : i ∈ A) (free : ∀ x ∈ C, reverseAt i x ∈ C)
    {f g j k : Input I → ℕ}
    (yes : Process _ (C.filter fun x => character A x = y) f j)
    (no : Process _ (C.filter fun x => ¬ character A x = y) g k) :
    Process _ C (fun x => (if character A x = y then f x else g x) + 1)
      (fun x => if character A x = y then j x else k x + 1) :=
  .split (fun x => character A x = y) true (fun _ => halves C A i y sy hi free) yes no

/-- One identity gives both the forecast tail and the older-vertex match bound. -/
theorem average (a b : ℚ) (norm : a*(1+b) = 2) (p : Process Ω C F J) :
    ∑ x ∈ C, a^(F x)*b^(J x) = (C.card : ℚ) := by
  induction p with
  | stop C => simp
  | @split C P dp active f g j k fair yes no ha hb =>
    rw [← sum_filter_add_sum_filter_not C P]
    have eq₁ : ∀ x ∈ C.filter P,
        a^((if P x then f x else g x)+active.toNat) *
          b^(if P x then j x else k x+active.toNat) =
        a^active.toNat * (a^(f x)*b^(j x)) := by
      intro x hx
      rw [if_pos (mem_filter.mp hx).2,if_pos (mem_filter.mp hx).2,pow_add]
      ring
    have eq₂ : ∀ x ∈ C.filter (fun x => ¬P x),
        a^((if P x then f x else g x)+active.toNat) *
          b^(if P x then j x else k x+active.toNat) =
        (a^active.toNat*b^active.toNat) * (a^(g x)*b^(k x)) := by
      intro x hx
      rw [if_neg (mem_filter.mp hx).2,if_neg (mem_filter.mp hx).2,pow_add,pow_add]
      ring
    rw [sum_congr rfl eq₁,sum_congr rfl eq₂,← mul_sum,← mul_sum,ha,hb,
      ← divided C P,Nat.cast_add]
    cases active
    · simp
    rw [fair rfl]
    simp only [Bool.toNat_true,pow_one]
    have eq := congrArg (fun t : ℚ => t * ((C.filter fun x => ¬P x).card : ℚ)) norm
    dsimp at eq
    linarith

theorem tail (p : Process Ω C F J) (f j : ℕ) :
    (4/3 : ℚ)^f * (1/2 : ℚ)^j * (C.filter fun x => f ≤ F x ∧ J x ≤ j).card ≤ C.card := by
  let S := C.filter fun x => f ≤ F x ∧ J x ≤ j
  let u := fun x => (4/3 : ℚ)^(F x) * (1/2 : ℚ)^(J x)
  have t : ∀ x ∈ S, (4/3 : ℚ)^f * (1/2 : ℚ)^j ≤ u x := by
    intro x hx
    obtain ⟨i,l⟩ := (mem_filter.mp hx).2
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) i)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) l) (by positivity) (by positivity)
  have e : ∑ x ∈ C, u x = C.card := average _ _ (by norm_num) p
  have r := (sum_le_sum t).trans ((sum_le_sum_of_subset_of_nonneg
     (show S ⊆ C from filter_subset _ _) (fun x _ _ => show 0 ≤ u x by unfold u; positivity)).trans e.le)
  rw [sum_const,nsmul_eq_mul,mul_comm] at r
  exact r

theorem hit (p : Process Ω C F J) (f : ℕ) :
    2^f * (C.filter fun x => f ≤ F x ∧ J x = 0).card ≤ C.card := by
  let S := C.filter fun x => f ≤ F x ∧ J x = 0
  let u := fun x => (2 : ℚ)^(F x) * 0^(J x)
  have t : ∀ x ∈ S, (2 : ℚ)^f ≤ u x := by
    intro x hx
    obtain ⟨i,l⟩ := (mem_filter.mp hx).2
    unfold u
    rw [l,pow_zero,mul_one]
    exact pow_le_pow_right₀ (by norm_num) i
  have e : ∑ x ∈ C, u x = C.card := average _ _ (by norm_num) p
  have r := (sum_le_sum t).trans ((sum_le_sum_of_subset_of_nonneg
     (show S ⊆ C from filter_subset _ _) (fun x _ _ => show 0 ≤ u x by unfold u; positivity)).trans e.le)
  rw [sum_const,nsmul_eq_mul,mul_comm] at r
  exact_mod_cast r

end Forecast

end Direct.Peak
