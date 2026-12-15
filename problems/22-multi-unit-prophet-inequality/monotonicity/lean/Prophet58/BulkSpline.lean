import Prophet58.BulkTest
import Prophet58.PairLine
import Prophet58.Tree

/-! An integer certificate of curvature and a Lipschitz bound.
The independent variable for the loss is the absolute deviation of
twice a probability from one. -/
namespace Prophet58.Bulk
noncomputable section

def cut (a t : ℝ) : ℝ := max 0 (t-a)
def node (i : ℕ) := (i:ℝ)/width
def mass (w : Weight) := (w.mass:ℝ)/scale
def rate (l : List Weight) : ℝ := (speed l:ℝ)/(scale*width:ℝ)
def coeff (l : List Weight) (i : ℕ) : ℝ := (active i l:ℝ)/scale

def loss : List Weight → ℝ → ℝ
  | [], _ => 0
  | w::l, t => mass w * cut (node w.index) t ^ 2 + loss l t

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]
theorem width_pos : (0:ℝ) < width := by norm_num [width]
theorem node_nn (i : ℕ) : 0 ≤ node i := div_nonneg (Nat.cast_nonneg _) width_pos.le
theorem mass_nn (w : Weight) : 0 ≤ mass w := div_nonneg (Nat.cast_nonneg _) scale_pos.le
theorem coeff_nn (l : List Weight) (i : ℕ) : 0 ≤ coeff l i :=
  div_nonneg (Nat.cast_nonneg _) scale_pos.le

variable {x y t a : ℝ} {l : List Weight} {i : ℕ}
theorem cut_nn (a t : ℝ) : 0 ≤ cut a t := le_max_left _ _
theorem cut_mono (a : ℝ) : Monotone (cut a) :=
  fun _ _ h => max_le_max le_rfl (sub_le_sub_right h _)

theorem cut_diff (a : ℝ) (h : x ≤ y) (hu : y ≤ 1) :
    cut a y ^ 2 - cut a x ^ 2 ≤ 2*(y-x)*cut a 1 := by
  have b : cut a y ≤ cut a x + (y-x) := by
    apply max_le (add_nonneg (cut_nn _ _) (sub_nonneg.mpr h))
    linarith only [show x-a ≤ cut a x from le_max_right _ _]
  have s : cut a y + cut a x ≤ 2*cut a 1 := by
    linarith only [cut_mono a hu,cut_mono a (h.trans hu)]
  have v := mul_le_mul (show cut a y-cut a x ≤ y-x by linarith only [b]) s
    (add_nonneg (cut_nn _ _) (cut_nn _ _)) (sub_nonneg.mpr h)
  linarith only [v]

theorem cut_at (i j : ℕ) : cut (node i) (node j) = (↑(j-i:ℕ):ℝ)/width := by
  unfold cut node
  rcases le_total i j with e|e
  · rw [← sub_div, max_eq_right (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr e)) width_pos.le),
      Nat.cast_sub e]
  rw [max_eq_left (sub_nonpos.mpr
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) width_pos.le)),Nat.sub_eq_zero_of_le e]
  simp

theorem rate_cons (w : Weight) (l : List Weight) :
    rate (w::l) = mass w * cut (node w.index) 1 + rate l := by
  have u := width_pos
  have v := scale_pos
  have r : node width = 1 := div_self u.ne'
  rw [← r,cut_at,rate,rate,speed,Nat.cast_add,Nat.cast_mul,mass]
  field_simp

theorem loss_at (l : List Weight) (j : ℕ) :
    loss l (node j) = (raw j l:ℝ)/(scale*(width:ℝ)^2) := by
  have u := width_pos
  have v := scale_pos
  induction l with
  | nil => simp [loss,raw]
  | cons w l ih =>
    rw [loss,cut_at,ih,raw,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,mass]
    field_simp

theorem loss_nn (l : List Weight) (x : ℝ) : 0 ≤ loss l x := by
  induction l with
  | nil => exact le_rfl
  | cons w l ih => exact add_nonneg (mul_nonneg (mass_nn _) (sq_nonneg _)) ih

theorem loss_mono (l : List Weight) : Monotone (loss l) := by
  induction l with
  | nil => exact monotone_const
  | cons w l ih =>
    intro x y h
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (cut_nn _ _) (cut_mono _ h) 2) (mass_nn _)) (ih h)

theorem max_rate (hc : check l = true) : rate l ≤ 1 := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [rate,div_le_one (mul_pos scale_pos width_pos)]
  exact_mod_cast hc.1.2

theorem loss_bound (hc : check l = true) (hx : x ≤ 1) : loss l x < 2/5 := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h : (5:ℝ)*raw width l < 2*scale*(width:ℝ)^2 := by exact_mod_cast hc.1.1
  refine (loss_mono l hx).trans_lt ?_
  rw [← show node width = 1 from div_self width_pos.ne',loss_at,
      div_lt_div_iff₀ (mul_pos scale_pos (pow_pos width_pos _)) (by norm_num)]
  linarith only [h]

theorem loss_change (l : List Weight) (h : x ≤ y) (hu : y ≤ 1) :
    loss l y - loss l x ≤ 2*(y-x)*rate l := by
  induction l with
  | nil => simp [rate,speed,loss]
  | cons w l ih =>
    rw [loss,loss,rate_cons]
    linarith only [ih,mul_le_mul_of_nonneg_left (cut_diff (node w.index) h hu) (mass_nn w)]

theorem cell (hx : 0 ≤ t) (hu : t ≤ 1) :
    ∃ i, i < width ∧ node i ≤ t ∧ t ≤ node (i+1) := by
  let i := min ⌊t*width⌋₊ (width-1)
  have a : i ≤ ⌊t*width⌋₊ := min_le_left _ _
  have b : i ≤ width-1 := min_le_right _ _
  have u := width_pos
  refine ⟨i,by unfold width at *;omega,?_,?_⟩
  · rw [node,div_le_iff₀ u]
    exact (Nat.cast_le.mpr a).trans (Nat.floor_le (by positivity))
  rw [node,le_div_iff₀ u,Nat.cast_succ]
  rcases le_total ⌊t*width⌋₊ (width-1) with h|h
  · rw [show i=⌊t*width⌋₊ from min_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  rw [show i=width-1 from min_eq_right h]
  norm_num [width]
  linarith only [hu]

theorem certified_curvature (hc : check l = true) (hx : 0 ≤ t) (hu : t ≤ 1) :
    ∃ i, node i ≤ t ∧ 1 ≤ 8*(2/5-loss l t)*coeff l i := by
  obtain ⟨i,hi,hl,hr⟩ := cell hx hu
  rw [check,Bool.and_eq_true] at hc
  have v := List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi)
  rw [curvature,decide_eq_true_eq] at v
  have b : 5*(scale:ℝ)^2*(width:ℝ)^2 +
      40*raw (i+1) l*(active i l:ℝ) ≤ 16*scale*(width:ℝ)^2*active i l := by exact_mod_cast v
  refine ⟨i,hl,?_⟩
  have c := mul_le_mul_of_nonneg_right (loss_mono l hr) (coeff_nn l i)
  have z : 1 ≤ 8*(2/5-loss l (node (i+1)))*coeff l i := by
    rw [loss_at,coeff]
    norm_num [width,scale] at b ⊢
    linarith only [b]
  linarith only [z,c]

end
end Prophet58.Bulk
