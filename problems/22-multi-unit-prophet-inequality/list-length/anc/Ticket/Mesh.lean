import Prophet58.Empirical
import Mathlib.Tactic.LinearCombination

/-! The bilinear interpolant of min on an equally spaced mesh. -/
namespace Prophet58.Ticket
noncomputable section
open Set Threshold MeasureTheory Filter

def x (n i : ℕ) : ℝ := (i:ℝ)/((n:ℝ)+1)
def cell (n : ℕ) (q : ℝ) := min ⌊((n:ℝ)+1)*q⌋₊ n
def frac (n : ℕ) (q : ℝ) := ((n:ℝ)+1)*q-cell n q

variable {q p : ℝ}
set_option maxHeartbeats 900000

theorem x_mono (n : ℕ) : Monotone (x n) :=
  fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem x_range (n : ℕ) {i : ℕ} (h : i ≤ n+1) : x n i ∈ unit := by
  refine ⟨by unfold x; positivity,
    (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast h

theorem dx (n i : ℕ) : x n (i+1) - x n i = 1/((n:ℝ)+1) := by
  rw [x,x,Nat.cast_succ,← sub_div,add_sub_cancel_left]

theorem index (n : ℕ) (q : ℝ) : cell n q ≤ n := min_le_right _ _

theorem frac_range (n : ℕ) (h : q ∈ unit) : frac n q ∈ unit := by
  have g := mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) h.1
  constructor
  · exact sub_nonneg.mpr ((Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le g))
  apply sub_le_iff_le_add'.mpr
  rw [cell,Nat.cast_min]
  rcases le_total (↑⌊((n:ℝ)+1)*q⌋₊ : ℝ) n with a|a
  · rw [min_eq_left a]
    exact (Nat.lt_floor_add_one _).le
  rw [min_eq_right a]
  exact mul_le_of_le_one_right (by positivity) h.2

theorem bary (n : ℕ) (q : ℝ) :
    (1-frac n q)*x n (cell n q)+frac n q*x n (cell n q+1) = q := by
  unfold x frac
  rw [Nat.cast_succ]
  field_simp
  ring

def interp (n : ℕ) (q p : ℝ) :=
  (1-frac n q)*min p (x n (cell n q)) + frac n q*min p (x n (cell n q+1))

theorem outside (n : ℕ) (hq : q ∈ unit) (hp : p ∈ unit) (h : cell n q < cell n p) :
    interp n q p = q ∧ interp n p q = q := by
  obtain ⟨f,g⟩ := frac_range n hq
  obtain ⟨u,v⟩ := frac_range n hp
  have k := x_mono n (show cell n q+1 ≤ cell n p from h)
  have a := x_mono n (Nat.le_succ (cell n q))
  have b := x_mono n (Nat.le_succ (cell n p))
  have y : x n (cell n p) ≤ p := by
    linarith only [bary n p,mul_le_mul_of_nonneg_left b u]
  have z : q ≤ x n (cell n q+1) := by
    linarith only [bary n q,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr g)]
  unfold interp
  rw [min_eq_right (a.trans (k.trans y)),min_eq_right (k.trans y),
    min_eq_left (z.trans k),min_eq_left (z.trans (k.trans b))]
  exact ⟨bary n q,by ring⟩

theorem symmetric (n : ℕ) (hq : q ∈ unit) (hp : p ∈ unit) :
    interp n q p = interp n p q := by
  rcases lt_trichotomy (cell n q) (cell n p) with h|h|h
  · obtain ⟨a,b⟩ := outside n hq hp h
    exact a.trans b.symm
  · have inside (z : ℝ) (hz : z ∈ unit) :
        x n (cell n z) ≤ z ∧ z ≤ x n (cell n z+1) := by
      have a := x_mono n (Nat.le_succ (cell n z))
      obtain ⟨f,g⟩ := frac_range n hz
      constructor
      · linarith only [bary n z,mul_le_mul_of_nonneg_left a f]
      · linarith only [bary n z,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr g)]
    obtain ⟨u,v⟩ := inside p hp
    obtain ⟨f,g⟩ := inside q hq
    have a := bary n q
    rw [h] at f g a
    unfold interp
    rw [h,min_eq_right u,min_eq_left v,min_eq_right f,min_eq_left g]
    linear_combination frac n p * a - frac n q * bary n p
  obtain ⟨a,b⟩ := outside n hp hq h
  exact b.trans a.symm

theorem interp_cont (n : ℕ) (q : ℝ) : Continuous (interp n q) := by
  unfold interp
  fun_prop

theorem cell_meas (n : ℕ) : Measurable (cell n) := by
  have h : Monotone (cell n) := fun _ _ h =>
    min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))) le_rfl
  exact h.measurable

theorem frac_meas (n : ℕ) : Measurable (frac n) :=
  (measurable_const.mul measurable_id).sub
    ((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp (cell_meas n))

theorem compose {α : Type} [MeasurableSpace α] (n : ℕ)
    {u v : α → ℝ} (h : Measurable u) (g : Measurable v) :
    Measurable (fun z => interp n (u z) (v z)) := by
  have c := (cell_meas n).comp h
  have a : Measurable (fun z => x n (cell n (u z))) :=
    (measurable_of_countable (x n)).comp c
  have b : Measurable (fun z => x n (cell n (u z)+1)) :=
    (measurable_of_countable (fun i => x n (i+1))).comp c
  have f := (frac_meas n).comp h
  exact ((measurable_const.sub f).mul (g.min a)).add (f.mul (g.min b))

theorem interp_le (n : ℕ) (hq : q ∈ unit) (hp : 0 ≤ p) :
    ‖interp n q p‖ ≤ q := by
  obtain ⟨u,v⟩ := frac_range n hq
  unfold interp
  have a := (x_range n ((index n q).trans (Nat.le_succ n))).1
  have b := (x_range n (Nat.succ_le_succ (index n q))).1
  rw [Real.norm_of_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr v) (le_min hp a)) (mul_nonneg u (le_min hp b)))]
  exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr v))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) u)).trans_eq (bary n q)

end
end Prophet58.Ticket
