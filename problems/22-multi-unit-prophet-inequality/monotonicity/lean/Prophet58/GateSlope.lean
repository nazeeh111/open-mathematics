import Prophet58.GateMean

/-! A supporting line that connects adjacent numbers of selections. -/
namespace Prophet58.Gate
noncomputable section

def value (j : ℕ) (x : ℝ) :=
  if x ≤ (j:ℝ) then left j (j-x) else x

def slope (j : ℕ) (x : ℝ) :=
  if x ≤ (j:ℝ) then below j (j-x) else (1:ℝ)

theorem value_nonneg (j : ℕ) (x : ℝ) : 0 ≤ value j x := by
  unfold value
  split
  · exact left_pos j (by linarith)
  · linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

theorem value_ge (j : ℕ) (x : ℝ) : x ≤ value j x := by
  unfold value
  split
  next h =>
    have hx := sub_nonneg.mpr h
    have u := left_tangent j (le_refl (0:ℝ)) hx
    rw [left_zero] at u
    have v := mul_le_mul_of_nonneg_left (below_range j (le_refl (0:ℝ))).2 hx
    linarith only [u,v]
  · exact le_rfl

theorem tangent (j : ℕ) (y x : ℝ) :
    value j y + (x-y)*slope j y ≤ value j x := by
  by_cases hy : y ≤ (j:ℝ)
  · have h := sub_nonneg.mpr hy
    unfold value slope
    rw [if_pos hy,if_pos hy]
    split
    next hx =>
      convert left_tangent j h (sub_nonneg.mpr hx) using 1
      ring
    next hx =>
      have a := left_tangent j h (le_refl (0:ℝ))
      rw [left_zero] at a
      have b := mul_le_mul_of_nonneg_left (below_range j h).2
        (show (0:ℝ) ≤ x-j by linarith)
      linarith only [a,b]
  rw [show value j y = y by simp [value,hy],
      show slope j y = 1 by simp [slope,hy]]
  linarith only [value_ge j x]

theorem adjacent (j : ℕ) (x : ℝ) :
    value j (x-1) = value (j+1) x - slope (j+1) x := by
  unfold value slope
  rw [Nat.cast_succ, show (j:ℝ)-(x-1)=j+1-x by ring]
  by_cases hx : x ≤ (j:ℝ)+1
  · rw [if_pos hx, if_pos hx, if_pos (show x-1 ≤ (j:ℝ) by linarith),left]
    ring
  rw [if_neg hx, if_neg hx, if_neg (show ¬ x-1 ≤ (j:ℝ) by linarith)]

theorem increase (j : ℕ) (x : ℝ) : value j x ≤ value (j+1) x := by
  have a := tangent (j+1) (x+1) x
  have b := adjacent j (x+1)
  rw [add_sub_cancel_right] at b
  linarith only [a,b]

theorem move (j : ℕ) (y : ℝ) {g : ℝ} (hg : 0 ≤ g) (hu : g ≤ 1) :
    value j (y-g) ≤ value (j+1) y - g*slope (j+1) y := by
  have a := mul_le_mul_of_nonneg_left (tangent j (y-g) (y-1)) hg
  have b := mul_le_mul_of_nonneg_left ((tangent j (y-g) y).trans (increase j y))
    (sub_nonneg.mpr hu)
  rw [adjacent] at a
  linarith only [a,b]

theorem envelope (j : ℕ) (x : ℝ) {p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hu : g ≤ 1) :
    p * value j (x-(1-p)*g) + (1-p) * value (j+1) (x+p*g) ≤ value (j+1) x := by
  have a := mul_le_mul_of_nonneg_left (move j (x+p*g) hg hu) hp
  rw [show x+p*g-g=x-(1-p)*g by ring] at a
  linarith only [a,tangent (j+1) (x+p*g) x]

theorem at_root (j : ℕ) :
    value j 0 = j * ((j:ℝ)^j * Real.exp (-(j:ℝ)) / (j.factorial:ℝ)) := by
  rw [value,if_pos (Nat.cast_nonneg j),sub_zero,left_formula,sub_self,zero_mul,zero_add]
  rfl

end
end Prophet58.Gate
