import Prophet58.ChannelBill

/-! Uniform bounds for the normalized odds moment at an arbitrary
lower bound on the rejection budget. -/
namespace Prophet58.Dilation
open Channel
noncomputable section

variable {k m l j B : ℕ} {K M : ℝ}

def upper (B l : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (l+i)*B*upper B l i

def lower (B l : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => l*(B-i)*lower B l i

def price (B l j : ℕ) := (upper B l j:ℝ)/lower B l j

theorem base_pos (hl : 0 < l) (hj : j ≤ B) : 0 < lower B l j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    rw [lower]
    exact Nat.mul_pos (Nat.mul_pos hl (by omega)) (ih (by omega))

theorem quotient_succ (_hl : 0 < l) (hj : j < B) :
    price B l (j+1) =
      price B l j * (((l:ℝ)+j)/l * ((B:ℝ)/(B-j:ℝ))) := by
  simp only [price,upper,lower,Nat.cast_mul,Nat.cast_sub hj.le,Nat.cast_add]
  rw [div_mul_div_comm, div_mul_div_comm]
  congr 1 <;> ring

theorem odds_factor (hl : 0 < l) (hu : (l:ℝ) ≤ K)
    (hm : (B:ℝ) ≤ M) (hj : j < B) :
    (M/K)*((K+j)/(M-j)) ≤ ((l:ℝ)+j)/l * ((B:ℝ)/(B-j:ℝ)) := by
  have p : 0 < (l:ℝ) := by exact_mod_cast hl
  have x : (j:ℝ) < B := by exact_mod_cast hj
  have y : (j:ℝ) < M := x.trans_le hm
  have q := p.trans_le hu
  have s := sub_pos.mpr x
  have t := sub_pos.mpr y
  rw [show M/K*((K+j)/(M-j)) = (K+j)/K*(M/(M-j)) by field_simp;ring]
  have a : (K+(j:ℝ))/K ≤ ((l:ℝ)+j)/l := by
    rw [div_le_div_iff₀ q p]
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) j)]
  have b : M/(M-j) ≤ (B:ℝ)/(B-j:ℝ) := by
    rw [div_le_div_iff₀ t s]
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) j)]
  have mp := (Nat.cast_nonneg (α:=ℝ) B).trans hm
  exact mul_le_mul a b (div_nonneg mp t.le) (by positivity)

theorem quotient_step (hl : 0 < l) (hu : (l:ℝ) ≤ K)
    (hm : (B:ℝ) ≤ M) (hj : j < B) :
    price B l j * ((M/K)*((K+j)/(M-j))) ≤ price B l (j+1) := by
  rw [quotient_succ hl hj]
  apply mul_le_mul_of_nonneg_left (odds_factor hl hu hm hj)
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem weighted_moment (hl : 0 < l) (hu : l ≤ k+1)
    (hm : B ≤ m+2) (hj : j+1 ≤ B) :
    coeff (k+1) (m+2) j * moment k m j ≤ price B l (j+1) := by
  have lo : (l:ℝ) ≤ k+1 := by exact_mod_cast hu
  have hi : (B:ℝ) ≤ m+2 := by exact_mod_cast hm
  induction j with
  | zero =>
    apply le_trans _ (quotient_step hl lo hi (by omega : 0 < B))
    rw [moment_zero,coeff,price,upper,lower]
    push_cast
    have h : 0 < (k:ℝ)+1 := by positivity
    have p : 0 < (m:ℝ)+2 := by positivity
    apply le_of_eq
    field_simp
    ring
  | succ i ih =>
    let K : ℝ := k+1
    let M : ℝ := m+2
    let x : ℝ := (i:ℝ)+1
    have hp : 0 < K := by unfold K;positivity
    have mp : 0 < M := by unfold M;positivity
    have hx : 0 < M-x := by
      have t : x < (B:ℝ) := by unfold x;exact_mod_cast (show i+1 < B by omega)
      exact sub_pos.mpr (t.trans_le hi)
    have eq : coeff K M (i+1) * moment k m (i+1) =
        coeff K M i * moment k m i * ((M/K)*((K+x)/(M-x))) := by
      rw [moment_step (by omega)]
      change coeff K M (i+1)*(moment k m i*((K+x)/(M-x))) = _
      unfold coeff
      rw [pow_succ _ (i+1)]
      ring
    have step := quotient_step hl lo hi (by omega : i+1 < B)
    rw [Nat.cast_succ] at step
    rw [eq]
    exact (mul_le_mul_of_nonneg_right (ih (by omega))
      (mul_nonneg (div_nonneg mp.le hp.le)
        (div_nonneg (add_nonneg hp.le (by unfold x;positivity)) hx.le))).trans step

theorem bill (C : Calibration k m) (hl : 0 < l) (hu : l ≤ k+1)
    (hm : B ≤ m+2) (hj : j+1 ≤ B) :
    coeff (k+1) (m+2) j * sumFee (pay j) C.t ≤
      val (k+1) (k+m+3) * price B l (j+1) := by
  have a : 0 ≤ val (k+1) (k+m+3) :=
    val_lower (fun L => div_nonneg (online_nonnegative _ _ _)
      (L.positive.le.trans (prophet_min L _ _)))
  have b : 0 ≤ coeff (k+1) (m+2) j := by unfold coeff;positivity
  have h := mul_le_mul_of_nonneg_left (pay_bound C (by omega : j ≤ m+1)) b
  rw [mul_left_comm _ (val _ _) (moment _ _ _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (weighted_moment hl hu hm hj) a)

end
end Prophet58.Dilation
