import Direct.TollOuter

/-! Accounting for arbitrary interleavings with integer path weights. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {I : Type} {S A : Finset I} {u w r : I → ℕ} {n m z : ℕ}

/-- The same comparisons apply to path counts under a common
denominator and to remaining cherries on a deterministic path. -/
inductive Track (S : Finset I) (u : I → ℕ) (n : ℕ) :
    (I → ℕ) → ℕ → ℕ → Prop
  | start (pos : ∀ i ∈ S, 0 < u i) : Track S u n u n 0
  | pass {w m z l} (t : Track S u n w m z) (small : l ≤ m) : Track S u n w l z
  | half {w m z l} (t : Track S u n w m z) (small : 2*l ≤ m) : Track S u n w l (z+1)
  | block {w m z l} (t : Track S u n w m z) {r : I → ℕ} {i : I} (hit : i ∈ S)
      (pos : 0 < r i) (le : r i ≤ w i) (elsewhere : ∀ j ∈ S, j ≠ i → r j = w j)
      (next : l*w i ≤ m*r i) : Track S u n r l z

theorem Track.locate (t : Track S u n w m z) : ∀ i ∈ S, 0 < w i ∧ w i ≤ u i := by
  induction t with
  | start a => exact fun i hi => ⟨a i hi, le_rfl⟩
  | pass _ _ ih => exact ih
  | half _ _ ih => exact ih
  | @block w m z l t r i hit pos le elsewhere next ih =>
    intro j hj
    by_cases e : j = i
    · subst j; exact ⟨pos,le.trans (ih i hit).2⟩
    rw [elsewhere j hj e]
    exact ih j hj

theorem Track.balance (t : Track S u n w m z) :
    m * 2^z * ∏ i ∈ S, u i ≤ n * ∏ i ∈ S, w i := by
  induction t with
  | start => simp
  | pass _ s ih =>
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s)) ih
  | half _ s ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ 2, ← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s)) ih
  | @block w m z l t r i hit pos le elsewhere next ih =>
    have keep : ∏ j ∈ S.erase i, r j = ∏ j ∈ S.erase i, w j :=
      prod_congr rfl fun j hj => elsewhere j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    apply Nat.le_of_mul_le_mul_right _ (t.locate i hit).1
    calc
      _ = (l*w i)*(2^z*∏ j ∈ S, u j) := by ac_rfl
      _ ≤ (m*r i)*(2^z*∏ j ∈ S, u j) := Nat.mul_le_mul_right _ next
      _ = (m*2^z*∏ j ∈ S, u j)*r i := by ac_rfl
      _ ≤ (n*∏ j ∈ S, w j)*r i := Nat.mul_le_mul_right _ ih
      _ = _ := by
        rw [← mul_prod_erase _ w hit, ← mul_prod_erase _ r hit, keep]
        ac_rfl

theorem Track.collect (t : Track S u n w m z) (sel : A ⊆ S)
    (done : ∀ i ∈ A, w i = 1) :
    m * (∏ i ∈ A, u i) * 2^z ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ (prod_pos
    (fun i hi => (t.locate i (mem_sdiff.mp hi).1).1 : ∀ i ∈ S \ A, 0 < w i))
  have d : ∏ i ∈ S \ A, w i ≤ ∏ i ∈ S \ A, u i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (t.locate i (mem_sdiff.mp hi).1).2)
  calc
    _ ≤ m * (∏ i ∈ A, u i) * 2^z * (∏ i ∈ S \ A, u i) := Nat.mul_le_mul_left _ d
    _ = m * 2^z * (∏ i ∈ S, u i) := by rw [← prod_sdiff sel]; ac_rfl
    _ ≤ _ := t.balance.trans (by rw [← prod_sdiff (f := w) sel, prod_eq_one done, mul_one])

end Direct.GraphGate
