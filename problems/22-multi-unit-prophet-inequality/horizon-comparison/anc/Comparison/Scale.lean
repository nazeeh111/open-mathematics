import Prophet58.ChannelRates
import Prophet58.MarginPrice

/-!
A step affine in the reciprocal selection budget. The arithmetic–geometric
mean inequality controls its scale throughout a rectangle. The two
coordinates of the moment estimate move in opposite directions, so just
one corner is needed for the loss and the upper bound on the infimum.
-/
namespace Prophet58.Support
noncomputable section
open Affine

variable {K K₀ K₁ M m L t : ℝ}

def unitStep (L m K : ℝ) := (1/L + L*(1/m + 1/K))/2

theorem unitStep_pos (hl : 0 < L) (hm : 0 < m) (hk : 0 < K) :
    0 < unitStep L m K := by
  unfold unitStep
  positivity

theorem unitStep_antitone (hl : 0 < L) (hk : 0 < K) (hK : K ≤ K₁) :
    unitStep L m K₁ ≤ unitStep L m K :=
  div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (one_div_le_one_div_of_le hk hK)) hl.le)) (by norm_num)

/-- Equality is possible when M = m and L is the size at the given budgets. -/
theorem unitStep_bound (hl : 0 < L) (hm : 0 < m) (hM : m ≤ M) (hk : 0 < K) :
    1 ≤ unitStep L m K * size K M := by
  have mp := hm.trans_le hM
  have dp := size_pos hk mp
  have u : unitStep L M K ≤ unitStep L m K :=
    div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (one_div_le_one_div_of_le hm hM) le_rfl) hl.le)) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right u dp.le)
  have inv : (1/M + 1/K)*size K M = 1/size K M := by
    field_simp
    linarith only [size_sq hk mp]
  have eq : unitStep L M K * size K M = (size K M/L + L/size K M)/2 := by
    rw [unitStep,div_mul_eq_mul_div,add_mul,mul_assoc,inv]
    ring
  rw [eq]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (size K M - L)]

theorem unitStep_affine (hk : 0 < K) :
    K * unitStep L m K = K * ((1/L + L*(1/m))/2) + L/2 := by
  rw [unitStep,← mul_div_assoc,mul_add,mul_left_comm K L,mul_add,
    mul_one_div K K,div_self hk.ne']
  ring

/-- This form uses the same weights as the supporting-line interpolation. -/
theorem unitStep_mix (h₀ : 0 < K₀) (h₁ : 0 < K₁) (hk : 0 < K)
    (k : K = (1-t)*K₀ + t*K₁) :
    K * unitStep L m K =
      (1-t)*K₀*unitStep L m K₀ + t*K₁*unitStep L m K₁ := by
  rw [unitStep_affine hk,mul_assoc _ K₀,mul_assoc _ K₁,
    unitStep_affine h₀,unitStep_affine h₁,k]
  ring

/-- Raising the selection budget and lowering the pass budget increases
the first coordinate and decreases the second. -/
theorem corner_coordinates (hk : 0 < K) (hK : K ≤ K₁) (hm : 0 < m) (hM : m ≤ M) :
    size K M/M ≤ size K₁ m/m ∧ size K₁ m/K₁ ≤ size K M/K := by
  have kp := hk.trans_le hK
  have mp := hm.trans_le hM
  have a := size_pos hk mp
  have b := size_pos kp hm
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity),
      Margin.quotient_left hk mp,Margin.quotient_left kp hm]
    exact Margin.quotient_mono hk hm hK hM
  · rw [← sq_le_sq₀ (by positivity) (by positivity),
      Margin.quotient_right kp hm,Margin.quotient_right hk mp]
    exact Margin.quotient_mono hm hk hM hK

theorem target_corner (hk : 5 ≤ K) (hK : K ≤ K₁) (hm : 18 ≤ m) (hM : m ≤ M) :
    Moment.target (size K₁ m/m) (size K₁ m/K₁) ≤
      Moment.target (size K M/M) (size K M/K) := by
  have kp : 0 < K := by linarith only [hk]
  have mp : 0 < m := by linarith only [hm]
  have pos := mp.trans_le hM
  have dp := size_pos kp pos
  obtain ⟨d,e⟩ := corner_coordinates kp hK mp hM
  have u : size K₁ m/m ≤ 1/2 := by
    rw [show size K₁ m = size m K₁ by unfold size; rw [mul_comm K₁ m,add_comm K₁ m]]
    exact Margin.half_rate (by linarith only [hm]) (kp.trans_le hK)
  exact Channel.target_mono (div_nonneg dp.le pos.le) (div_nonneg dp.le kp.le)
    d e (u.trans (by norm_num)) (Margin.half_rate (by linarith only [hk]) pos)

/-- Integer test at the largest K and smallest M. Dlo and Dhi bound the
size in millionths. The positive linear term uses Dlo and all three
subtracted terms use Dhi. The last comparison clears the common
denominator 100000 S² K₁² m². -/
def allow (K₁ m : ℕ) (Dlo Dhi C : ℕ) : Bool :=
  let S := Channel.S
  decide (5 ≤ K₁ ∧ 18 ≤ m ∧
    Dlo^2*(K₁+m) ≤ S^2*K₁*m ∧ S^2*K₁*m ≤ Dhi^2*(K₁+m) ∧
    100000*C*S*K₁^2*m^2 + Dhi^2*(1500*m^2 + 10000*K₁*m + 10300*K₁^2) ≤
      15265*S^2*K₁^2*m^2 + 11750*Dlo*S*K₁*m^2)

set_option maxHeartbeats 1200000 in
private theorem scalar {s x y c : ℝ} (hs : 0 < s) (hk : 0 < K) (hm : 0 < m)
    (h : 100000*c*s*K^2*m^2 + y^2*(1500*m^2 + 10000*K*m + 10300*K^2) ≤
      15265*s^2*K^2*m^2 + 11750*x*s*K*m^2) :
    c/s ≤ 15265/100000 + (1175/10000*(x/(s*K)) -
      15/1000*(y/(s*K)*(y/(s*K))) - 1/10*(y/(s*m)*(y/(s*K))) -
      103/1000*(y/(s*m)*(y/(s*m)))) := by
  have cleared : 15265/100000 + (1175/10000*(x/(s*K)) -
      15/1000*(y/(s*K)*(y/(s*K))) - 1/10*(y/(s*m)*(y/(s*K))) -
      103/1000*(y/(s*m)*(y/(s*m)))) =
      (15265*s^2*K^2*m^2 + 11750*x*s*K*m^2 -
        y^2*(1500*m^2 + 10000*K*m + 10300*K^2))/(100000*s^2*K^2*m^2) := by
    field_simp
    ring
  rw [cleared,div_le_div_iff₀ hs (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h hs.le]

section
open Channel (S S_pos)
variable {k n Dlo Dhi C : ℕ}

theorem allow_size (h : allow k n Dlo Dhi C = true) :
    (Dlo:ℝ) ≤ S * size k n ∧ (S:ℝ) * size k n ≤ Dhi := by
  simp only [allow,decide_eq_true_eq] at h
  obtain ⟨hk,hn,lo,hi,_⟩ := h
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have dp := size_pos kp np
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow]
    apply le_of_mul_le_mul_right _ (add_pos kp np)
    rw [mul_assoc,size_sq kp np,← mul_assoc]
    exact_mod_cast lo
  · rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow]
    apply le_of_mul_le_mul_right _ (add_pos kp np)
    rw [mul_assoc,size_sq kp np,← mul_assoc]
    exact_mod_cast hi

theorem allow_corner (h : allow k n Dlo Dhi C = true) :
    (C:ℝ)/S ≤ Moment.target (size k n/n) (size k n/k) ∧
    (Dlo:ℝ)/(S*(k:ℝ)) ≤ size k n/k := by
  obtain ⟨lo,hi⟩ := allow_size h
  simp only [allow,decide_eq_true_eq] at h
  obtain ⟨hk,hn,_,_,v⟩ := h
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have dp := size_pos kp np
  have bot : (Dlo:ℝ)/(S*(k:ℝ)) ≤ size k n/k := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀' S_pos).mpr lo) kp.le
  refine ⟨?_,bot⟩
  have top : size k n ≤ (Dhi:ℝ)/S := (le_div_iff₀' S_pos).mpr hi
  have d := div_le_div_of_nonneg_right top np.le
  have e := div_le_div_of_nonneg_right top kp.le
  rw [div_div] at d e
  apply le_trans (scalar (c:=C) (x:=Dlo) (y:=Dhi) S_pos kp np (by exact_mod_cast v))
  unfold Moment.target
  have d0 := div_nonneg dp.le np.le
  have e0 := div_nonneg dp.le kp.le
  linarith only [bot,mul_self_le_mul_self e0 e,mul_le_mul d e e0 (d0.trans d),
    mul_self_le_mul_self d0 d]

theorem allow_bounds (h : allow k n Dlo Dhi C = true)
    (hk : 5 ≤ K) (hK : K ≤ k) (hM : (n:ℝ) ≤ M) :
    (C:ℝ)/S ≤ Moment.target (size K M/M) (size K M/K) ∧
    (Dlo:ℝ)/(S*(k:ℝ)) ≤ size K M/K := by
  have hm : (18:ℝ) ≤ n := by
    simp only [allow,decide_eq_true_eq] at h
    exact_mod_cast h.2.1
  obtain ⟨a,b⟩ := allow_corner h
  exact ⟨a.trans (target_corner hk hK hm hM),
    b.trans (corner_coordinates (by linarith only [hk]) hK (by linarith only [hm]) hM).2⟩

theorem allow_target (h : allow k n Dlo Dhi C = true)
    (hk : 5 ≤ K) (hK : K ≤ k) (hM : (n:ℝ) ≤ M) :
    (C:ℝ)/S ≤ Moment.target (size K M/M) (size K M/K) :=
  (allow_bounds h hk hK hM).1

theorem allow_estimate (h : allow k n Dlo Dhi C = true)
    (hk : 5 ≤ K) (hK : K ≤ k) (hM : (n:ℝ) ≤ M) :
    1 - Moment.estimate K M/K ≤ 1 - (C:ℝ)/S * ((Dlo:ℝ)/(S*(k:ℝ))) := by
  obtain ⟨a,b⟩ := allow_bounds h hk hK hM
  change 1 - (size K M * Moment.target (size K M/M) (size K M/K))/K ≤ _
  rw [mul_comm (size K M),mul_div_assoc]
  exact sub_le_sub_left (mul_le_mul a b (by positivity)
    ((div_nonneg (Nat.cast_nonneg _) S_pos.le).trans a)) 1

end
end
end Prophet58.Support
