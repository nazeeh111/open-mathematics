import Direct.RelayWords

/-! Common runs bound the sum of two partner budgets. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {A B D : Finset I}
  {w K : I → ℕ} {q V P H : ℕ}

/-- Price of all required partners up to the very last one visited
on a common path. Here j is the giant at the corresponding section. -/
theorem arm_prefix {j : I} (pos : ∀ i, 1 ≤ w i)
    (sub : A ⊆ D) (paid : j ∈ D) (apart : j ∉ A)
    (large : V ≤ 2^(3*q)*w j) (cap : (∏ i ∈ D, w i) ≤ V) :
    (∏ i ∈ A, w i) ≤ 2^(3*q) := by
  have e := prod_le_prod_of_subset_of_one_le' (f := w)
    (insert_subset paid sub) (fun i _ _ => pos i)
  rw [prod_insert apart] at e
  apply Nat.le_of_mul_le_mul_left _ (pos j)
  rw [mul_comm (w j) (2^(3*q))]
  exact e.trans (cap.trans large)

theorem both_arms (pos : ∀ i, 1 ≤ w i)
    (a : (∏ i ∈ A, w i) ≤ 2^(3*q)) (b : (∏ i ∈ B, w i) ≤ 2^(3*q)) :
    (∏ i ∈ A ∪ B, w i) ≤ 2^(6*q) := by
  have e : 0 < ∏ i ∈ A ∩ B, w i := prod_pos (fun i _ => pos i)
  calc
    _ ≤ (∏ i ∈ A ∪ B, w i) * ∏ i ∈ A ∩ B, w i := Nat.le_mul_of_pos_right _ e
    _ = (∏ i ∈ A, w i)*(∏ i ∈ B, w i) := prod_union_inter
    _ ≤ 2^(3*q)*2^(3*q) := Nat.mul_le_mul a b
    _ = _ := by rw [← pow_add,show 3*q+3*q=6*q by omega]

omit [DecidableEq I] in
theorem extras (cap : (∏ i ∈ A, w i) ≤ 2^(6*q))
    (fee : ∀ i ∈ A, 2^(K i) ≤ (w i)^H) :
    (∑ i ∈ A, K i) ≤ 6*H*q := by
  have p := prod_le_prod' fee
  rw [prod_pow,prod_pow_eq_pow_sum] at p
  have m := p.trans (Nat.pow_le_pow_left cap H)
  rw [← pow_mul,show 6*q*H=6*H*q by ring] at m
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp m

theorem extras_scale (ordinary : P ≤ 6240*q)
    (anti : V ≤ 2*(3*q+1)) {d g k f : ℕ}
    (pins : d ≤ 4*(3*q+1))
    (four : g ≤ 8*(3*q+1)) (two : k ≤ 4*(3*q+1)) (cost : f ≤ 6*H*q)
    (p : 0 < q) :
    P+V+d+g+k+f ≤ (6312+6*H)*q := by
  rw [add_mul]
  omega

end Direct.Relay
