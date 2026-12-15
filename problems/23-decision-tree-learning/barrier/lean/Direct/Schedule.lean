import Direct.Costs

/-! The parameter choice covers every sufficiently large number of
variables, with an absolute bound on the logarithm of the padded
dimension. Exponents in this module count bits. -/

namespace Direct.Numeric

set_option maxHeartbeats 1200000

def capacity (u : ℕ) := 256*u * (2^(256*u-7))^32
def base (r : ℕ) := 1024 + 2^24*(r+1)
def cutoff (r : ℕ) := capacity (base r) + 1
def constantFactor := 2 * (2^263)^32
def timeFactor := (2*2^24+1) * 33 * constantFactor

theorem cap_mono {u v : ℕ} (h : u ≤ v) : capacity u ≤ capacity v := by
  unfold capacity
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (absorb (by omega)) 32)

theorem adjacent {v : ℕ} (pos : 1 ≤ v) :
    256*(v+1) * (2^(256*(v+1)))^32 ≤ constantFactor * capacity v := by
  have exp : 256*(v+1) = 263 + (256*v-7) := by omega
  have fac : 2^(256*(v+1)) = (2:ℕ)^263 * 2^(256*v-7) := by rw [exp,pow_add]
  calc
    _ ≤ (2*(256*v)) * (2^(256*(v+1)))^32 := Nat.mul_le_mul_right _ (by omega)
    _ = constantFactor * capacity v := by
      rw [fac,mul_pow]
      unfold constantFactor capacity
      ac_rfl

theorem choose_u {r m : ℕ} (large : cutoff r ≤ m) :
    ∃ u, base r < u ∧ m ≤ capacity u ∧
      256*u * (2^(256*u))^32 ≤ constantFactor*m := by
  have exists_u : ∃ u, m ≤ capacity u :=
    ⟨m, (show m ≤ 256*m by omega).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by decide))))⟩
  let u := Nat.find exists_u
  have fit : m ≤ capacity u := Nat.find_spec exists_u
  have lower : base r < u := by
    by_contra! small
    have up := cap_mono small
    unfold cutoff at large
    omega
  have big : 1024 < u := lt_of_le_of_lt (Nat.le_add_right _ _) lower
  have prev : capacity (u-1) < m := lt_of_not_ge
    (Nat.find_min exists_u (show u-1 < u by omega))
  have step := adjacent (v := u-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at step
  exact ⟨u,lower,fit,step.trans (Nat.mul_le_mul_left _ prev.le)⟩

theorem round_inner {b : ℕ} (big : 2 ≤ b) :
    ∃ v L, b ≤ 2^v ∧ 2^v ≤ 2*b ∧ 2^v * L = 2^b := by
  let v := Nat.clog 2 b
  have hv : 0 < v := Nat.clog_pos (by decide) big
  have upper : v ≤ b := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (below_two b).le
  refine ⟨v,2^(b-v),Nat.le_pow_clog (by decide) b,?_,?_⟩
  · have prev := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) big
    change (2:ℕ)^v.pred < b at prev
    calc
      _ = 2^v.pred*2 := by rw [← pow_succ,show v.pred+1 = v from Nat.succ_pred_eq_of_pos hv]
      _ ≤ _ := by omega
  rw [← pow_add,Nat.add_sub_of_le upper]

theorem variable_bound {u m : ℕ} (fit : m ≤ capacity u) :
    m ≤ (2^(256*u))^33 := by
  apply fit.trans
  unfold capacity
  have up : 2^(256*u-7) ≤ (2:ℕ)^(256*u) := absorb (Nat.sub_le _ _)
  exact (Nat.mul_le_mul (below_two (256*u)).le (Nat.pow_le_pow_left up 32)).trans_eq
    (by rw [pow_succ _ 32,mul_comm])

theorem clause_bound {u m c : ℕ} (big : 1024 ≤ u) (fit : m ≤ capacity u)
    (cs : c ≤ (2*m)^3) : c ≤ (2^(256*u))^128 := by
  let H := 2^(256*u)
  have hp : 0 < H := Nat.pow_pos (by decide)
  have low : 2 ≤ H := by
    change 2^1 ≤ 2^(256*u)
    exact absorb (by omega)
  have bound : 2*m ≤ H^34 := (Nat.mul_le_mul low (variable_bound fit)).trans_eq
    (by change H*H^33 = H^34; rw [pow_succ H 33,mul_comm])
  apply cs.trans
  apply (Nat.pow_le_pow_left bound 3).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hp (by decide)

theorem time_bound {u m : ℕ} (fit : m ≤ capacity u)
    (upper : 256*u*(2^(256*u))^32 ≤ constantFactor*m) :
    Nat.log 2 (2^(2*(2^24*(2^(256*u))^32)+1)) * Nat.log 2 m ≤ timeFactor*m := by
  have logm := Nat.log_mono_right (b := 2) (variable_bound fit)
  rw [← pow_mul,Nat.log_pow (by decide)] at logm
  rw [Nat.log_pow (by decide)]
  have pos : 0 < ((2:ℕ)^(256*u))^32 := Nat.pow_pos (Nat.pow_pos (by decide))
  calc
    _ ≤ ((2*2^24+1)*(2^(256*u))^32)*(256*u*33) :=
      Nat.mul_le_mul (by linarith only [pos]) logm
    _ = (2*2^24+1)*33*(256*u*(2^(256*u))^32) := by ac_rfl
    _ ≤ (2*2^24+1)*33*(constantFactor*m) := Nat.mul_le_mul_left _ upper
    _ = timeFactor*m := by unfold timeFactor; ac_rfl

end Direct.Numeric
