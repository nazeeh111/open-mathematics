import Direct.Characters

/-! From code distance to a bound for a parity sampled with replacement.
Counting all gate coins avoids a coupling or independence premise. -/
open Finset Direct.Coding
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity

variable {N t J : ℕ}

def Distant (U : Hom t N) := ∀ x, x ≠ 0 →
  N ≤ 128 * (univ.filter fun i => U x i ≠ 0).card

theorem decreasing {n b : ℕ} (le : b ≤ n) (density : n ≤ 128*(n-b)) :
    2*b^128 ≤ n^128 := by
  by_cases e : b = 0
  · simp [e]
  have step := Direct.Count.nat_bernoulli b (n-b) 128
  rw [Nat.add_sub_of_le le] at step
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero e)
  have cap := Nat.mul_le_mul_right (b^128) (le.trans density)
  linarith only [cap,step]

theorem draw_count (N R : ℕ) : Fintype.card (Draw N R) = (2*N)^R := by
  simp [Draw,Fintype.card_fun,mul_comm]

theorem decay (U : Hom t N) (dist : Distant U) {x : Word t} (ne : x ≠ 0) (J : ℕ) :
    2^(4*J) * (2*(zeros (U x)).card)^(512*J) ≤ Fintype.card (Draw N (512*J)) := by
  have v := dist x ne
  have key := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => U x i = 0)
  rw [card_univ,Fintype.card_fin] at key
  have balance : (zeros (U x)).card+(univ.filter fun i => U x i ≠ 0).card=N := key
  have loss : 2*(zeros (U x)).card^128 ≤ N^128 := by
    apply decreasing <;> omega
  have h := Nat.pow_le_pow_left loss (4*J)
  rw [mul_pow,← pow_mul,← pow_mul,show 128*(4*J)=512*J by ring] at h
  rw [draw_count,mul_pow,mul_pow]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left (2^(512*J)) h

theorem single (U : Hom t N) (dist : Distant U) (pos : 0 < t) (cap : t ≤ J) :
    (4*2^t) * (blind U (512*J)).card ≤ 5*Fintype.card (Draw N (512*J)) := by
  let M := Fintype.card (Draw N (512*J))
  let cost := fun x => (2*(zeros (U x)).card)^(512*J)
  have point : ∀ x : Word t, 2^(4*J)*cost x ≤
      (if x = 0 then 2^(4*J)*M else 0) + M := by
    intro x
    split
    next z =>
      subst x
      have eq : cost 0 = M := by simp [cost,M,zeros,draw_count,mul_comm]
      rw [eq]
      exact Nat.le_add_right _ _
    next ne =>
      rw [zero_add]
      exact decay U dist ne _
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  rw [← mul_sum,sum_add_distrib,Fintype.sum_ite_eq',sum_const,nsmul_eq_mul,card_univ] at h
  have card : Fintype.card (Word t) = 2^t := by simp [Word,Bit,Fintype.card_fun,ZMod.card]
  have ratio : 4*2^t ≤ 2^(4*J) := by
    rw [show (4:ℕ)=2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [card] at h
  rw [mul_assoc,character]
  change 4 * (∑ x, cost x) ≤ 5*M
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(4*J) by positivity)
  linarith only [h,Nat.mul_le_mul_right M ratio]

end Direct.Parity
