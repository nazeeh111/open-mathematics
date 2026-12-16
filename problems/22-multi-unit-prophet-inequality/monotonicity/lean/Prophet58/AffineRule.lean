import Prophet58.AffineScale

/-! Recover the affine inequalities from integer comparisons for a
single row. The subtractions on the left of the grid are truncated
only when a nondecreasing affine function is evaluated at zero. -/
namespace Prophet58.Affine.Grid
noncomputable section

theorem bars {a b l r h v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hl : (T:ℝ)*S*l ≤ a) (hr : (T:ℝ)*S*r ≤ b)
    (hit : w*a+v*b ≤ (v+w)*T*h) :
    w/T*l+v/T*(r-0) ≤ (v/T+w/T)*(h/S) := by
  have i := mul_le_mul_of_nonneg_left hl hw
  have j := mul_le_mul_of_nonneg_left hr hv
  have p := Tpos
  have q := Spos
  field_simp
  rw [div_le_div_iff₀ p (mul_pos p q)]
  linarith only [i,j,hit]

theorem shift_index (d : Data) (i : ℕ) (hr : 0 < d.R) :
    d.x i-1 ≤ d.x (i-d.R) := by
  have r : 0 < (d.R:ℝ) := Nat.cast_pos.mpr hr
  have t := nonnegative_part i d.R
  unfold Data.x
  rw [le_div_iff₀ r]
  refine le_trans (le_of_eq ?_) t
  field_simp

namespace Data
variable (d : Data) {b i : ℕ}

def samples (b : ℕ) := column d.R d.last (d.row b)

theorem node_left (hr : 0 < d.R) (hi : i ≤ d.last)
    (good : d.node (d.row b) (d.row (b+1)) i = true) (t : Line (d.samples b)) :
    t.eval (d.x i-1) ≤ d.val (b+1) i := by
  simp only [node,Bool.and_eq_true,decide_eq_true_eq] at good
  have j := (Nat.sub_le i d.R).trans hi
  have u : t.eval (d.x (i-d.R)) ≤ d.val b (i-d.R) :=
    t.valid ⟨i-d.R,j,rfl,rfl⟩
  apply le_trans _ (u.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr good.1.1) Spos.le))
  exact add_le_add (mul_le_mul_of_nonneg_left (shift_index d i hr) t.lo) le_rfl

theorem node_right (hr : 0 < d.R) (ha : d.a ≤ P) (hi : i ≤ d.last)
    (good : d.node (d.row b) (d.row (b+1)) i = true) :
    stencil (d.samples (b+1)) (d.samples b) (d.x i) (d.val (b+1) i)
      ((1-d.low)*d.step i) (d.high*d.step i) 0 := by
  simp only [node,Bool.and_eq_true,decide_eq_true_eq] at good
  intro l t
  rw [d.widthL ha,d.widthR]
  have bound := Nat.mul_le_mul_right T hi
  have a := clamped l hr ((Nat.sub_le _ _).trans bound) (left_dist hr i (d.left i))
  have e := clamped t hr (good.1.2.trans bound) (right_dist hr i (d.right i))
  unfold val
  exact bars (by positivity) (by positivity) a e (by exact_mod_cast good.2)

theorem usable (hr : 0 < d.R) (ha : d.a ≤ P) (hn : 0 < d.n)
    (guards : scan d.jump (d.last+1) = true)
    (nodes : scan (d.node (d.row b) (d.row (b+1))) (d.last+1) = true) :
    Row (d.n+1) (d.samples (b+1)) (d.samples b) d.low d.high := by
  constructor
  · rintro x c ⟨i,hi,rfl,rfl⟩ t
    exact d.node_left hr hi (read_scan nodes (Nat.lt_succ_of_le hi)) t
  · rintro x c ⟨i,hi,rfl,rfl⟩
    have small := Nat.lt_succ_of_le hi
    exact ⟨d.step i,div_nonneg (Nat.cast_nonneg _) Jpos.le,
      d.pass hn hr ha i (read_scan guards small),
      d.node_right hr ha hi (read_scan nodes small)⟩

end Data
end
end Prophet58.Affine.Grid
