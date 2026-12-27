import Direct.RelayProduct

/-! At most r upper replies, even if some are outside the desired support. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {S D J : Finset I}
  {V r q N : ℕ} {w : I → ℕ}

/-- Sharp price estimate at one cutoff, keeping the number of
upper positions. A missing upper request frees one unit of q. -/
theorem one_cut (few : S.card ≤ r) (large : V ≤ 2^q * ∏ i ∈ S, w i)
    (eq : J = upper w S (2^q)) :
    J ⊆ S ∧ V ≤ 2^((r-J.card+1)*q) * ∏ i ∈ J, w i := by
  have sub : J ⊆ S := by rw [eq];exact filter_subset _ _
  have n := card_sdiff_add_card_eq_card sub
  have all : ∀ i ∈ S \ J, w i ≤ 2^q := by
    intro i m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    rw [eq] at b
    exact le_of_not_gt (fun h => b (mem_filter.mpr ⟨a,h⟩))
  have low : (∏ i ∈ S \ J, w i) ≤ 2^((r-J.card)*q) := by
    calc
      _ ≤ ∏ _i ∈ S \ J, 2^q := prod_le_prod' all
      _ = 2^((S \ J).card*q) := by rw [prod_const,← pow_mul,mul_comm q]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  rw [← prod_sdiff sub] at large
  refine ⟨sub,?_⟩
  rw [add_mul,one_mul,add_comm ((r-J.card)*q),pow_add,mul_assoc]
  exact large.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low))

theorem cap_outside (pos : ∀ i, 0 < w i)
    (cost : V ≤ 2^((r-J.card+1)*q) * ∏ i ∈ J, w i)
    (sub : J ⊆ D) (cap : (∏ i ∈ D, w i) ≤ V) :
    ((upper w D (2^q)) \ J).card ≤ r-J.card := by
  let X := (upper w D (2^q)) \ J
  have inside : X ⊆ D \ J := by
    intro i h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(mem_filter.mp a).1,b⟩
  have bill : (∏ i ∈ X, w i) ≤ 2^((r-J.card+1)*q) := by
    apply Nat.le_of_mul_le_mul_right _ (prod_pos (s := J) (fun i _ => pos i))
    apply le_trans _ (cap.trans cost)
    rw [← prod_sdiff sub]
    exact Nat.mul_le_mul_right _
      (prod_le_prod_of_subset_of_one_le' inside (fun i _ _ => pos i))
  by_contra! h
  have p : 0 < X.card := (Nat.zero_le _).trans_lt h
  have u : 2^(X.card*q) < ∏ i ∈ X, w i := by
    rw [mul_comm,pow_mul]
    calc
      _ < (2^q+1)^X.card := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.ne_of_gt p)
      _ = ∏ _i ∈ X, (2^q+1) := by rw [prod_const]
      _ ≤ _ := prod_le_prod' fun i hi => (mem_filter.mp (mem_sdiff.mp hi).1).2
  exact (Nat.not_lt_of_le bill)
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right q h)).trans_lt u)

end Direct.Relay
