import Prophet58.ChannelPower
import Prophet58.ChannelInput

/-! A finite polygon of supporting prices. Tangents to a single
power lie above the linearly interpolated charges on every cell.
The last tangent controls the infinite ray. -/
namespace Prophet58.Channel
noncomputable section
set_option maxHeartbeats 800000

def weight (μ : ℕ) : ℝ := (μ:ℝ)/priceUnit
def rateOf (p : ℕ) : ℝ := (p:ℝ)/P
def anchor (x : ℕ) : ℝ := (x:ℝ)/U
def tangentSlope (j : ℕ) (x : ℝ) := ((j:ℝ)+1)*x^j
def tangentCost (j : ℕ) (x v : ℝ) :=
  tangentSlope j x * v - j*x^(j+1)

def Line (q y : ℝ) (p c : ℕ) := rateOf p*q-y ≤ rateOf c
def Accept (q y : ℝ) (v : Prices) :=
  q ≤ rateOf largest ∧ ∀ p c, (p,c) ∈ v → Line q y p c

variable {j μ p c x : ℕ} {q y t : ℝ}

theorem P_pos : 0 < (P:ℝ) := by norm_num [P]
theorem U_pos : 0 < (U:ℝ) := by norm_num [U]
theorem S_pos : 0 < (S:ℝ) := by norm_num [S]
theorem T_pos : 0 < (T:ℝ) := by norm_num [T]
theorem unit_pos : 0 < (priceUnit:ℝ) := by norm_num [priceUnit]
theorem weight_nn (μ : ℕ) : 0 ≤ weight μ :=
  div_nonneg (Nat.cast_nonneg _) unit_pos.le
theorem anchor_nn (x : ℕ) : 0 ≤ anchor x :=
  div_nonneg (Nat.cast_nonneg _) U_pos.le

theorem side_real (h : side j μ p c x = true) :
    rateOf c ≤ weight μ * tangentCost j (anchor x) (rateOf p) := by
  have h₁ := P_pos
  have h₂ := U_pos
  have h₃ := unit_pos
  unfold side at h
  have e := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true h)
  push_cast at e
  have a (i : ℕ) : anchor x^i * (U:ℝ)^i = (x:ℝ)^i := by
    rw [← mul_pow,anchor, div_mul_cancel₀ _ h₂.ne']
  have t : tangentCost j (anchor x) (rateOf p) * ((U:ℝ)^(j+1)*P) =
      ((j:ℝ)+1)*x^j*p*U - j*x^(j+1)*(P:ℝ) := by
    rw [tangentCost,tangentSlope,sub_mul]
    conv_rhs => rw [← a (j+1),← a j,← show rateOf p * (P:ℝ) = p from
      div_mul_cancel₀ _ h₁.ne']
    rw [pow_succ (U:ℝ) j]
    ring
  have z : (0:ℝ) < (U:ℝ)^(j+1)*P := by positivity
  apply le_of_mul_le_mul_right _ z
  rw [mul_assoc (weight μ),t,weight,rateOf,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_div_iff₀ h₁ h₃]
  have hP := mul_le_mul_of_nonneg_left e h₁.le
  linarith only [hP]

theorem beyond_real (h : beyond j μ x = true) :
    rateOf largest ≤ weight μ * tangentSlope j (anchor x) := by
  have h₁ := P_pos
  have h₂ := U_pos
  have h₃ := unit_pos
  unfold beyond at h
  have e := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true h)
  push_cast at e
  unfold rateOf weight tangentSlope anchor
  rw [div_pow,← mul_div_assoc,div_mul_div_comm,div_le_div_iff₀ h₁ (by positivity)]
  linarith only [e]

theorem support_power (ht : 0 ≤ t)
    (h : t*q-y ≤ weight μ*tangentCost j (anchor x) t) :
    t*q-weight μ*t^(j+1) ≤ y := by
  have b := mul_le_mul_of_nonneg_left
    (power_line j (anchor_nn x) ht) (weight_nn μ)
  unfold tangentCost tangentSlope at h
  linarith only [h,b]

theorem move (a b : ℝ)
    (h : a*q-y ≤ weight μ*tangentCost j (anchor x) a)
    (hn : (b-a)*(q-weight μ*tangentSlope j (anchor x)) ≤ 0) :
    b*q-y ≤ weight μ*tangentCost j (anchor x) b := by
  unfold tangentCost at h ⊢
  linarith only [h,hn]

theorem ray (ps : List (ℕ × ℕ × ℕ)) (s : slopeChain j μ p x ps = true)
    (h : Accept q y (lines ps)) (ht : 0 ≤ t) (hp : rateOf p ≤ t)
    (l : rateOf p*q-y ≤ weight μ*tangentCost j (anchor x) (rateOf p)) :
    t*q-weight μ*t^(j+1) ≤ y := by
  induction ps generalizing p x with
  | nil =>
    have u := h.1.trans (beyond_real (show beyond j μ x = true from s))
    exact support_power ht (move _ _ l
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (sub_nonpos.mpr u)))
  | cons z ps ih =>
    obtain ⟨p',c',x'⟩ := z
    simp only [slopeChain,Bool.and_eq_true] at s
    have e : Line q y p' c' := h.2 _ _ (by simp [lines])
    rcases le_total (rateOf p') t with a|a
    · have z : Accept q y (lines ps) :=
        ⟨h.1,fun u v g => h.2 u v (List.mem_cons_of_mem _ g)⟩
      exact ih s.2 z a (le_trans e (side_real s.1.2))
    rcases le_total q (weight μ*tangentSlope j (anchor x)) with u|u
    · exact support_power ht (move _ _ l
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (sub_nonpos.mpr u)))
    exact support_power ht (move _ _ (le_trans e (side_real s.1.1.2))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) (sub_nonneg.mpr u)))

theorem prices_sound {ps : List (ℕ × ℕ × ℕ)}
    (s : slopeTest j μ ps = true) (h : Accept q y (lines ps))
    (hy : 0 ≤ y) (ht : 0 ≤ t) :
    t*q-weight μ*t^(j+1) ≤ y := by
  cases ps with
  | nil => simp [slopeTest] at s
  | cons z ps =>
    obtain ⟨p,c,x⟩ := z
    simp only [slopeTest,Bool.and_eq_true,decide_eq_true_eq] at s
    obtain ⟨⟨rfl,u⟩,v⟩ := s
    have e : Line q y p 0 := h.2 _ _ (by simp [lines])
    rcases le_total (rateOf p) t with a|a
    · have z : Accept q y (lines ps) :=
        ⟨h.1,fun u v g => h.2 u v (List.mem_cons_of_mem _ g)⟩
      exact ray ps v z ht a (le_trans e (side_real u))
    have z : 0 ≤ weight μ*t^(j+1) := mul_nonneg (weight_nn μ) (pow_nonneg ht _)
    rcases le_total 0 q with w|w
    · have h' := mul_le_mul_of_nonneg_right a w
      unfold Line at e
      rw [show rateOf 0=0 by simp [rateOf]] at e
      linarith only [e,z,h']
    · linarith only [hy,z,mul_nonpos_of_nonneg_of_nonpos ht w]

end
end Prophet58.Channel
