import Prophet58.AffineFinish
import Prophet58.ReachPair

/-! The improved drop through four selections. -/
namespace Prophet58.Reach
noncomputable section
open Real Affine
set_option maxHeartbeats 900000
variable {k m T : ℕ}

theorem mid_pair (a : Band.covers 2 252) (l : 2 ≤ m) (u : m+1 ≤ 252) : Drop 2 (m+2) := by
  have x : (2:ℝ) ≤ m := by exact_mod_cast l
  have h := pairwise_gap l (by omega) (a _ l (by omega)) (a _ (by omega) u)
  have g : size 2 (m+2) < 3/2 := by
    rw [size,Real.sqrt_lt' (by norm_num),div_lt_iff₀ (by positivity)]
    linarith only [x]
  rw [Drop,show 2+(m+2)-1=m+3 by omega,show 2+(m+2)=m+4 by omega]
  push_cast
  refine lt_of_lt_of_le ?_ h
  rw [show (2:ℝ)+(m+2)-1=m+3 by ring,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [x,sq_nonneg ((m:ℝ)-2),
    mul_lt_mul_of_pos_right g (by positivity : (0:ℝ)<(m+4:ℝ)^2)]

theorem pair (a : Band.covers 2 252) (l : 2 ≤ m) : Drop 2 (m+2) := by
  by_cases h : m+1 ≤ 252
  · exact mid_pair a l h
  obtain ⟨C⟩ := calibration 1 m
  apply Affine.transfer C
  have p : size ((1:ℕ)+1 : ℝ) (m+2) = scale 1 m := by
    unfold size scale
    rw [show (↑(1:ℕ):ℝ)+1+(m+2)=(↑(1:ℕ):ℝ)+m+3 by ring]
  rw [saving,p]
  exact pair_scaled (by omega) C

theorem few (hk : 1 ≤ k) (hu : k ≤ 4) (ht : k ≤ T) :
    5/2*requested k T ≤ 1/(100*T*((T:ℝ)+1-k)) := by
  have h : (k:ℝ) ≤ T := by exact_mod_cast ht
  have k4 : (k:ℝ) ≤ 4 := by exact_mod_cast hu
  have y : 0 < (T:ℝ)+1-k := by linarith only [h]
  have p : 0 < (T:ℝ) := Nat.cast_pos.mpr (hk.trans ht)
  have s : √(k*((T:ℝ)+1-k)/((T:ℝ)+1)) ≤ 2 := by
    rw [sqrt_le_iff,div_le_iff₀ (by positivity)]
    have g := mul_nonneg (sub_nonneg.mpr k4) (by positivity : 0 ≤ (T:ℝ)+1)
    exact ⟨by norm_num,by linarith only [sq_nonneg (k:ℝ),g]⟩
  rw [requested,units y (by positivity) p,← mul_div_assoc]
  refine le_trans (div_le_div_of_nonneg_right
    (show 5/2*(√(k*((T:ℝ)+1-k)/((T:ℝ)+1))/1000) ≤ 1/100 by linarith only [s])
    (by positivity)) ?_
  apply le_of_eq
  field_simp
  ring

theorem three_four (three : ∀ n : ℕ, 3 ≤ n →
      1/(100*n*(n-2:ℝ)) < IID.ratioInf 3 n - IID.ratioInf 3 (n+1))
    (four : ∀ n : ℕ, 4 ≤ n →
      1/(50*n*(n-3:ℝ)) < IID.ratioInf 4 n - IID.ratioInf 4 (n+1))
    (hl : 3 ≤ k) (hu : k ≤ 4) (ht : k ≤ T) :
    5/2*requested k T < IID.ratioInf k T - IID.ratioInf k (T+1) := by
  have a := few (by omega) hu ht
  rcases (show k=3 ∨ k=4 by omega) with rfl|rfl
  · rw [Nat.cast_ofNat,show (T:ℝ)+1-3=T-2 by ring] at a
    exact a.trans_lt (three T ht)
  rw [Nat.cast_ofNat,show (T:ℝ)+1-4=T-3 by ring] at a
  have p : 4 ≤ (T:ℝ) := by exact_mod_cast ht
  have x : 0 < (T:ℝ)-3 := by linarith only [p]
  have y : 0 < (T:ℝ) := by linarith only [p]
  exact a.trans_lt ((one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (50:ℝ) ≤ 100 by norm_num) y.le) x.le)).trans_lt (four T ht))

end
end Prophet58.Reach
