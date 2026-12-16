import Prophet58.AffineDrop
import Prophet58.AffinePair
import Prophet58.TrioStep

/-! The short initial segments of the earlier two- and three-choice
certificates suffice. Only the two imported coverage statements are
needed here. -/
namespace Prophet58.Affine
noncomputable section
variable {m : ℕ}

theorem two (a : Band.covers 2 63) (l : 2 ≤ m) (u : m+1 ≤ 63) : Drop 2 (m+2) := by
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

theorem three (a : Trio.covers 0 48) (u : m+1 ≤ 48) : Drop 3 (m+2) := by
  have h := Trio.comparison (m := m) (by omega) (a _ (by omega) (by omega)) (a _ (by omega) u)
  have g : size 3 (m+2) < 2 := by
    rw [size,Real.sqrt_lt' (by norm_num),div_lt_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  rw [Drop,show 3+(m+2)-1=m+4 by omega,show 3+(m+2)=m+5 by omega]
  push_cast
  refine lt_trans ?_ h
  rw [show (3:ℝ)+(m+2)-1=m+4 by ring,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right g (by positivity : (0:ℝ)<(m+4:ℝ)*(m+2)),
    show (0:ℝ) < (m+4:ℝ)*(m+2) by positivity]

end
end Prophet58.Affine
