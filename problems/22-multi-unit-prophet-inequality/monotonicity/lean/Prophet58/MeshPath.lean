import Prophet58.MeshOrbit

/-! Connect two uniform partitions by moving the first step.
The extension is continuous even when an intermediate entry vanishes. -/

namespace Prophet58.Mesh
noncomputable section
open Set Real

def width (n : ℕ) (t : ℝ) := (1-t)/(n:ℝ)

def path (a : ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, t => 1-t*(1+a)
  | i+1, t => update a (width n t) (path a n i t)

variable {a t s x : ℝ} {n i : ℕ}

theorem width_zero (n : ℕ) : width n 0 = size n := by simp [width,size]

theorem width_right (h : 2 ≤ n) : width n (size (n+1)) = size (n+1) := by
  have p : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [width,size,Nat.cast_succ];field_simp;ring

theorem width_bounds (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) :
    t ≤ width n t ∧ size (n+1) ≤ width n t ∧ width n t ≤ size n := by
  have w : Antitone (width n) := fun _ _ e =>
    div_le_div_of_nonneg_right (sub_le_sub_left e 1) (Nat.cast_nonneg _)
  have l := w ht.2
  have u := w ht.1
  rw [width_right h] at l
  rw [width_zero] at u
  exact ⟨ht.2.trans l,l,u⟩

theorem width_lt (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) :
    width n t < 1 := (width_bounds h ht).2.2.trans_lt (size_lt h)

theorem width_pos (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) :
    0 < width n t := (size_pos (show 2 ≤ n+1 by omega)).trans_le (width_bounds h ht).2.1

theorem path_start (a : ℝ) (n i : ℕ) : path a n i 0 = orbit a (size n) i := by
  induction i with
  | zero => simp [path,orbit]
  | succ i ih => rw [path,width_zero,ih,orbit]

theorem path_end (h : 2 ≤ n) (a : ℝ) (i : ℕ) :
    path a n i (size (n+1)) = orbit a (size (n+1)) (i+1) := by
  induction i with
  | zero =>
    rw [path,orbit,orbit,update_at zero_le_one,step,one_rpow]
    ring
  | succ i ih =>
    rw [path,width_right h,ih]
    conv_rhs => rw [orbit]

theorem path_cont (h : 2 ≤ n) (a : ℝ) (i : ℕ) :
    ContinuousOn (path a n i) (Icc 0 (size (n+1))) := by
  have c : Continuous (width n) := by unfold width;fun_prop
  induction i with
  | zero => simp only [path]; fun_prop
  | succ i ih =>
    have p : ContinuousOn (fun t => 1/(1-width n t)) (Icc 0 (size (n+1))) :=
      continuousOn_const.div (continuousOn_const.sub c.continuousOn)
        (fun _ ht => (sub_pos.mpr (width_lt h ht)).ne')
    have z : Continuous (fun x : ℝ => max 0 x) := continuous_const.max continuous_id
    have w : ContinuousOn (fun t => max 0 (path a n i t)) (Icc 0 (size (n+1))) :=
      z.comp_continuousOn ih
    have e := w.rpow p
      (fun _ ht => Or.inr (one_div_pos.mpr (sub_pos.mpr (width_lt h ht))))
    simp only [path,update,step]
    exact ((continuousOn_const.sub c.continuousOn).mul e).sub (c.continuousOn.mul continuousOn_const)

theorem path_le (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) (ha : 0 ≤ a) (i : ℕ) :
    path a n i t ≤ 1 := by
  have hp := width_pos h ht
  induction i with
  | zero => exact sub_le_self _ (mul_nonneg ht.1 (by positivity))
  | succ i ih =>
    rw [path]
    exact (update_bound hp.le (width_lt h ht) ih a).trans
      ((sub_le_self _ (mul_nonneg hp.le ha)).trans (max_le zero_le_one ih))

theorem path_lower (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) (ha : 0 < a)
    (hf : 0 ≤ path a n n t) (hi : i ≤ n) :
    ((n:ℝ)-i)*(size (n+1)*a) ≤ path a n i t := by
  induction hi using Nat.decreasingInduction with
  | self => simpa using hf
  | of_succ i hi ih =>
    have hl := width_pos h ht
    have w := update_bound hl.le (width_lt h ht) (path_le h ht ha.le i) a
    rw [← path] at w
    have g := mul_le_mul_of_nonneg_right (width_bounds h ht).2.1 ha.le
    have v : (i:ℝ) < n := by exact_mod_cast hi
    have z := mul_pos (sub_pos.mpr v) (mul_pos (size_pos (show 2 ≤ n+1 by omega)) ha)
    rw [Nat.cast_succ] at ih
    have e : 0 < path a n i t :=
      (lt_max_iff.mp (show 0 < max 0 (path a n i t) by linarith only [ih,w,g,z])).resolve_left
        (lt_irrefl _)
    rw [max_eq_right e.le] at w
    linarith only [ih,w,g]

theorem path_pos (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) (ha : 0 < a)
    (hf : 0 ≤ path a n n t) (hi : i < n) : 0 < path a n i t :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr (show (i:ℝ) < n by exact_mod_cast hi))
    (mul_pos (size_pos (show 2 ≤ n+1 by omega)) ha)) (path_lower h ht ha hf hi.le)

end
end Prophet58.Mesh
