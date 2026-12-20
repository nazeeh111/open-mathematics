import Prophet58.LogSandwich
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic

/-! The truncated Poisson mean as a function of its rate. -/
namespace Prophet58.Gate
noncomputable section
open Real Set

def atom (j : ℕ) (s : ℝ) : ℝ := s^j * exp (-s) / (j.factorial : ℝ)

def below : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1, s => below j s + atom j s

def left : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1, s => left j s + below (j+1) s

theorem atom_step (j : ℕ) (s : ℝ) :
    (j+1:ℝ)*atom (j+1) s = s*atom j s := by
  have q : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  unfold atom
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

theorem atom_nonneg (j : ℕ) {s : ℝ} (h : 0 ≤ s) : 0 ≤ atom j s := by
  unfold atom
  positivity

theorem atom_deriv (j : ℕ) (s : ℝ) :
    HasDerivAt (atom (j+1)) (atom j s - atom (j+1) s) s := by
  have q : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have e := (hasDerivAt_id' s).neg.exp
  unfold atom
  convert ((hasDerivAt_pow (j+1) s).mul e).div_const
    (((j+1).factorial:ℕ) : ℝ) using 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

theorem below_deriv (j : ℕ) (s : ℝ) :
    HasDerivAt (below (j+1)) (-atom j s) s := by
  induction j with
  | zero =>
    simpa [below,atom] using (hasDerivAt_id' s).neg.exp
  | succ j ih =>
    change HasDerivAt (fun x => below (j+1) x + atom (j+1) x)
      (-atom (j+1) s) s
    convert ih.add (atom_deriv j s) using 1
    ring

theorem left_deriv (j : ℕ) (s : ℝ) :
    HasDerivAt (left j) (-below j s) s := by
  induction j with
  | zero => simpa [left,below] using hasDerivAt_const s (0:ℝ)
  | succ j ih =>
    change HasDerivAt (fun x => left j x + below (j+1) x)
      (-(below j s + atom j s)) s
    rw [neg_add]
    exact ih.add (below_deriv j s)

theorem below_anti (j : ℕ) : AntitoneOn (below j) (Ici 0) := by
  cases j with
  | zero => intro x _ y _ _; exact le_rfl
  | succ j =>
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t _ => (below_deriv j t).continuousAt.continuousWithinAt
    · exact fun t _ => (below_deriv j t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(below_deriv j t).deriv]
    exact neg_nonpos.mpr (atom_nonneg _ (interior_subset ht))

theorem below_zero (j : ℕ) : below (j+1) 0 = 1 := by
  induction j with
  | zero => simp [below,atom]
  | succ j ih => rw [below,ih]; simp [atom]

theorem below_range (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ below j s ∧ below j s ≤ 1 := by
  constructor
  · induction j with
    | zero => exact le_rfl
    | succ j ih => exact add_nonneg ih (atom_nonneg j hs)
  cases j with
  | zero => exact zero_le_one
  | succ j => exact (below_anti (j+1) left_mem_Ici hs hs).trans (below_zero j).le

theorem left_formula (j : ℕ) (s : ℝ) :
    left j s = (j-s)*below j s + j*atom j s := by
  induction j with
  | zero => simp [left,below]
  | succ j ih =>
    rw [left,ih,below,Nat.cast_succ,atom_step]
    ring

theorem left_zero (j : ℕ) : left j 0 = j := by
  induction j with
  | zero => simp [left]
  | succ j ih => rw [left,ih,below_zero,Nat.cast_succ]

theorem left_pos (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ left j s := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact add_nonneg ih (below_range _ hs).1

theorem left_tangent (j : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    left j s + (s-t)*below j s ≤ left j t := by
  have c : Continuous (left j) := continuous_iff_continuousAt.mpr
    (fun x => (left_deriv j x).continuousAt)
  rcases lt_trichotomy s t with h|h|h
  · obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (left j) (fun x => -below j x)
      h c.continuousOn (fun x _ => left_deriv j x)
    have l := below_anti j hs (hs.trans hu.1.le) hu.1.le
    have e := (eq_div_iff (sub_pos.mpr h).ne').mp he
    linarith only [e,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr h.le)]
  · rw [h,sub_self,zero_mul,add_zero]
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (left j) (fun x => -below j x)
    h c.continuousOn (fun x _ => left_deriv j x)
  have l := below_anti j (ht.trans hu.1.le) hs hu.2.le
  have e := (eq_div_iff (sub_pos.mpr h).ne').mp he
  linarith only [e,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr h.le)]

end
end Prophet58.Gate
