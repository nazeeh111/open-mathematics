import Prophet58.AffineSecant
import Prophet58.FirstDrop
import Prophet58.MeshComplete

/-! A convenient normalization of the desired strict inequality. -/
namespace Prophet58.Affine
noncomputable section
open Real

def Drop (K M : ℕ) : Prop :=
  size K M / (400*(M:ℝ)*((K:ℝ)+M-1)) < val K (K+M-1)-val K (K+M)

def saving {k m : ℕ} (C : Calibration k m) : Prop :=
  size (k+1) (m+2) / 400 < deficit C.t - cost (m+2) C.t

theorem transfer {k m : ℕ} (C : Calibration k m) (h : saving C) :
    Drop (k+1) (m+2) := by
  unfold Drop
  rw [show k+1+(m+2)-1=k+m+2 by omega,show k+1+(m+2)=k+m+3 by omega]
  have split (x y : ℝ) : x/(400*y) = (x/400)/y := by ring
  push_cast
  rw [show (k:ℝ)+1+(m+2)-1=k+m+2 by ring, mul_assoc 400,split]
  rw [lt_sub_iff_add_lt,add_comm]
  refine lt_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl (lt_min ?_ ?_)) C.comparison
  · exact div_lt_div_of_pos_right h (by positivity)
  have le : (m:ℝ)+2 ≤ (m+2:ℝ)*(k+m+2:ℝ) := by
    nlinarith [show 0 ≤ (m:ℝ) by positivity,show 0 ≤ (k:ℝ) by positivity]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left
    (div_nonneg (size_pos (by positivity) (by positivity)).le (by norm_num))
    (by positivity) le) (div_lt_div_of_pos_right h (by positivity))

theorem one_selection (M : ℕ) (hm : 1 ≤ M) : Drop 1 M := by
  have p : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have u : size 1 M ≤ 1 := by
    rw [size,sqrt_le_iff]
    refine ⟨zero_le_one, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith
  rw [Drop,show 1+M-1=M by omega,show 1+M=M+1 by omega,Nat.cast_one,
    show (1:ℝ)+M-1=M by ring]
  refine lt_trans ?_ (Mesh.drop hm)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg (M:ℝ)),mul_pos p p]

theorem first (K : ℕ) (hk : 1 ≤ K) : Drop K 1 := by
  obtain ⟨k,rfl⟩ : ∃ k, K=k+1 := ⟨K-1,by omega⟩
  have u : size (k+1) 1 ≤ 1 := by
    have e := size_lt (by positivity : 0 < (k:ℝ)+1) (by norm_num : (0:ℝ)<1)
    nlinarith only [e]
  rw [Drop,Nat.add_sub_cancel,Nat.cast_one,Nat.cast_succ,add_sub_cancel_right]
  refine lt_of_lt_of_le ?_ (First.drop k)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ k+2),
    Nat.cast_nonneg (α := ℝ) k]

end
end Prophet58.Affine
