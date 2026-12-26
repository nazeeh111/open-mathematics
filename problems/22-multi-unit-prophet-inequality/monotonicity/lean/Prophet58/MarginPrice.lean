import Prophet58.MarginRegions
import Prophet58.AffineSecant
import Prophet58.LedgerMath

/-! Arithmetic on a common grid for the two coordinates of the loss bound. -/
namespace Prophet58.Margin
noncomputable section
open Real Affine Ledger

theorem T_pos : (0:ℝ) < T := by norm_num [T]
theorem H_pos : (0:ℝ) < H := by norm_num [H]

def high (r : Area) : ℝ := (r.d:ℝ)/T
def low (r : Area) : ℝ := (r.e:ℝ)/T
def Area.amount (r : Area) (K M : ℝ) := size K M*((r.total:ℝ)/H)

variable {r : Area} {K M P Q : ℝ}

theorem Area.scalar (h : r.price = true) :
    (r.total:ℝ)/H + 1/400 ≤ Moment.target (high r) (low r) := by
  simp only [price,decide_eq_true_eq] at h
  have a : 100000*(T:ℝ)*T*r.total+(1500*(r.e:ℝ)*r.e+10000*r.d*r.e+10300*r.d*r.d)*H ≤
      (15015*(T:ℝ)*T+11750*T*r.e)*H := by exact_mod_cast h
  norm_num [T,H,high,low,Moment.target] at a ⊢
  linarith only [a]

def quotient (K M : ℝ) := K/(M*(K+M))

theorem quotient_left (hk : 0 < K) (hm : 0 < M) :
    (size K M / M)^2 = quotient K M := by
  unfold quotient size
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp
  ring

theorem quotient_right (hk : 0 < K) (hm : 0 < M) :
    (size K M / K)^2 = quotient M K := by
  rw [show size K M = size M K by unfold size;rw [mul_comm K M,add_comm K M]]
  exact quotient_left hm hk

theorem quotient_mono (hk : 0 < K) (hq : 0 < Q) (hu : K ≤ P) (hd : Q ≤ M) :
    quotient K M ≤ quotient P Q := by
  have hp := hk.trans_le hu
  have hm := hq.trans_le hd
  unfold quotient
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd (mul_pos hk hp).le,
    mul_le_mul hu (mul_self_le_mul_self hq.le hd) (mul_self_nonneg Q) hp.le]

theorem small_coordinates {P Q : ℝ}
    (hk : 0 < K) (hm : 0 < M) (hq : 0 < Q) (hu : K ≤ P) (hd : Q ≤ M)
    (a : P*T*T ≤ (r.d:ℝ)*r.d*Q*(P+Q))
    (b : (r.e:ℝ)*r.e*P*(P+Q) ≤ Q*T*T) :
    size K M/M ≤ high r ∧ low r ≤ size K M/K := by
  have hp := hk.trans_le hu
  have t := T_pos
  have d := size_pos hk hm
  constructor
  · unfold high
    rw [← sq_le_sq₀ (by positivity) (by positivity),quotient_left hk hm]
    apply (quotient_mono hk hq hu hd).trans
    unfold quotient
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [a]
  · unfold low
    rw [← sq_le_sq₀ (by positivity) (by positivity),quotient_right hk hm]
    apply le_trans _ (quotient_mono hq hk hd hu)
    unfold quotient
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [b]

theorem half_rate (hk : 4 ≤ K) (hm : 0 < M) : size K M/K ≤ 1/2 := by
  have p : 0 < K := by linarith only [hk]
  have h : size K M ^ 2 < K := by
    rw [show size K M = size M K by unfold size;rw [mul_comm K M,add_comm K M]]
    exact size_lt hm p
  rw [div_le_iff₀ p]
  nlinarith only [hk,h]

end
end Prophet58.Margin
