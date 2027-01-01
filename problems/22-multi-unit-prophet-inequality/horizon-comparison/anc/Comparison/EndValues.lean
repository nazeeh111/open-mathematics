import Comparison.CapacityTransfer

/-! Rounding is confined to two endpoints. Each proposed lower
bound is checked against the stopped estimate and each upper bound
against the scale in the saving. -/
namespace Prophet58.Capacity
open Channel Affine
noncomputable section
set_option maxHeartbeats 3600000

structure EndValue where
  lo : ℕ
  hi : ℕ
  c : ℕ

def EndValue.valid (e : EndValue) (K P : ℕ) := Support.allow K P e.lo e.hi e.c
def EndValue.top (e : EndValue) := (e.hi:ℝ)/S
def EndValue.amount (e : EndValue) := ((e.lo:ℝ)/S)*(e.c/S)

variable {K P A B j : ℕ} {F s μ R : ℝ} {e f : EndValue}

theorem EndValue.bounds (q : e.valid K P = true) :
    e.amount ≤ Moment.estimate K P ∧ size K P ≤ e.top := by
  obtain ⟨lo,hi⟩ := Support.allow_size q
  have b := (Support.allow_corner q).1
  have v := (div_le_iff₀' S_pos).mpr lo
  have w := (le_div_iff₀' S_pos).mpr hi
  have d := (div_nonneg (Nat.cast_nonneg (α:=ℝ) e.lo) S_pos.le).trans v
  exact ⟨mul_le_mul v b (by positivity) d,w⟩

theorem ends (a : e.valid A P = true) (b : f.valid B P = true)
    (nn : 0 ≤ s) (l : 0 ≤ (A:ℝ)-e.amount) (u : (A:ℝ)-e.amount ≤ (B:ℝ)-f.amount)
    (fl : s*e.top ≤ e.amount) (fr : s*f.top ≤ f.amount)
    (left : F+s*e.top + unitPrice R μ P A j*((A:ℝ)-e.amount) ≤ e.amount)
    (right : F+s*f.top + unitPrice R μ P B j*((B:ℝ)-f.amount) ≤ f.amount) :
    Span R μ P F s A B e.amount f.amount j := by
  obtain ⟨a₀,a₁⟩ := EndValue.bounds a
  obtain ⟨b₀,b₁⟩ := EndValue.bounds b
  have x := mul_le_mul_of_nonneg_left a₁ nn
  have y := mul_le_mul_of_nonneg_left b₁ nn
  have p : 0 < (A:ℝ) := by
    simp only [EndValue.valid,Support.allow,decide_eq_true_eq] at a
    exact Nat.cast_pos.mpr (by omega)
  exact ⟨p,a₀,b₀,l,u,x.trans fl,y.trans fr,
    (add_le_add (add_le_add le_rfl x) le_rfl).trans left,
    (add_le_add (add_le_add le_rfl y) le_rfl).trans right⟩

#print axioms ends
end
end Prophet58.Capacity
