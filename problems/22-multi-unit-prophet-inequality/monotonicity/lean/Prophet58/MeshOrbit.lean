import Prophet58.MeshSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-! A scalar trajectory with a continuous extension beyond its first zero. -/

namespace Prophet58.Mesh
noncomputable section
open Real Set

def update (a h x : ℝ) := step a h (max 0 x)

def orbit (a h : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => update a h (orbit a h i)

def size (n : ℕ) := 1 / (n:ℝ)

structure Boundary (n : ℕ) (a : ℝ) : Prop where
  hn : 2 ≤ n
  positive : 0 < a
  upper : a ≤ 1
  zero : orbit a (size n) n = 0

variable {n i : ℕ} {a h x : ℝ}

theorem size_pos (hn : 2 ≤ n) : 0 < size n := by
  have : 0 < n := by omega
  unfold size
  positivity

theorem size_lt (hn : 2 ≤ n) : size n < 1 :=
  (div_lt_one (show 0 < (n:ℝ) by exact_mod_cast (by omega : 0 < n))).mpr
    (by exact_mod_cast (by omega : 1 < n))

theorem update_at (hx : 0 ≤ x) (a h : ℝ) : update a h x = step a h x := by
  rw [update,max_eq_right hx]

theorem flat (a x : ℝ) : update a 0 x = max 0 x := by simp [update,step]

theorem update_bound (hh : 0 ≤ h) (ht : h < 1) (hx : x ≤ 1) (a : ℝ) :
    update a h x ≤ max 0 x - h*a := by
  have u := le_max_left (0:ℝ) x
  have v := sub_pos.mpr ht
  have w := rpow_le_self_of_le_one u (max_le zero_le_one hx)
    ((one_le_div v).mpr (sub_le_self _ hh))
  have e := mul_le_of_le_one_left (rpow_nonneg u (1/(1-h))) (sub_le_self 1 hh)
  unfold update step
  linarith only [w,e]

theorem orbit_le (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : h < 1) (i : ℕ) :
    orbit a h i ≤ 1 := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [orbit]
    exact (update_bound hh ht ih a).trans
      ((sub_le_self _ (mul_nonneg hh ha)).trans (max_le zero_le_one ih))

theorem continuous_orbit (ht : h < 1) (i : ℕ) :
    Continuous (fun a => orbit a h i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    simp only [orbit,update,step]
    have g := ((continuous_const (y := (0:ℝ))).max ih).rpow_const
      (p := 1/(1-h)) (fun _ => Or.inr (by have := sub_pos.mpr ht; positivity))
    exact (continuous_const.mul g).sub (continuous_const.mul continuous_id')

theorem initial_pos (ht : h < 1) (i : ℕ) : 0 < orbit 0 h i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih =>
    rw [orbit,update_at ih.le,step,mul_zero,sub_zero]
    exact mul_pos (sub_pos.mpr ht) (rpow_pos_of_pos ih _)

theorem last_le (hn : 2 ≤ n) : orbit 1 (size n) n ≤ 0 := by
  have h := size_pos hn
  have ht := size_lt hn
  have g : (n:ℝ)*size n = 1 := mul_div_cancel₀ _ (by exact_mod_cast (by omega : n ≠ 0))
  have t (i : ℕ) (hi : i ≤ n) : orbit 1 (size n) i ≤ 1-i*size n := by
    induction i with
    | zero => simp [orbit]
    | succ i ih =>
      have u := ih (by omega)
      have v : 0 ≤ 1-i*size n := sub_nonneg.mpr
        ((mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ n by exact_mod_cast (show i ≤ n by omega))
          h.le).trans_eq g)
      rw [orbit,Nat.cast_succ]
      apply (update_bound h.le ht (orbit_le zero_le_one h.le ht i) 1).trans
      linarith only [max_le v u]
  simpa only [g,sub_self] using t n le_rfl

theorem exists_boundary (hn : 2 ≤ n) : ∃ a, Boundary n a := by
  have ht := size_lt hn
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc' zero_le_one
    (continuous_orbit ht n).continuousOn
    (show (0:ℝ) ∈ Icc (orbit 1 (size n) n) (orbit 0 (size n) n) from
      ⟨last_le hn,(initial_pos ht n).le⟩)
  have hp : 0 < a := ha.1.lt_of_ne (by
    intro r
    rw [← r] at e
    exact (initial_pos ht n).ne' e)
  exact ⟨a,hn,hp,ha.2,e⟩

end
end Prophet58.Mesh
