import Direct.RelayInterval

/-! Two distinct price cuts and their comparison to the global threshold. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {q r a N j : ℕ}

/-- A lower price is globally low whenever an early round runs. -/
theorem below (a_eq : a = cut q r j) (small : j ≤ r) :
    (r+2)*a ≤ (r+2)^(r+1)*q := by
  rw [a_eq,← next,mul_comm ((r+2)^(r+1))]
  exact ordered q r (Nat.succ_le_succ small)

theorem separation (a_eq : a = cut q r j) (pos : 1 ≤ q) :
    q+r*a < (r+2)*a := by
  have le : q ≤ a := by
    rw [a_eq]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  rw [Nat.add_mul,add_comm (r*a)]
  omega

/-- Integer form of a strict lower bound P > V^(1-1/N). -/
def substantial (N V P : ℕ) : Prop := V^(N-1) < P^N

theorem substantial_of_short {V P H : ℕ}
    (n : 1 ≤ N) (budget : H^N < V) (h : V ≤ H*P) :
    substantial N V P := by
  have m := Nat.pow_le_pow_left h N
  rw [mul_pow] at m
  by_contra no
  have low := le_of_not_gt (show ¬ V^(N-1) < P^N from no)
  have hi := m.trans (Nat.mul_le_mul_left _ low)
  have v : 0 < V := lt_of_le_of_lt (Nat.zero_le _) budget
  have p : 0 < V^(N-1) := pow_pos v _
  have k : H^N * V^(N-1) < V^N := by
    calc
      _ < V * V^(N-1) := Nat.mul_lt_mul_of_pos_right budget p
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel n]
  exact (Nat.not_lt_of_le hi) k

end Direct.Relay
