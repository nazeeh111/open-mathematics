import Legendre

/-! The line sums used for quartic powers. The arrays are arbitrary
integer functions on the affine plane of order three. -/
namespace Legendre.Plane
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

abbrev Point := Fin 3 × Fin 3
abbrev Dir := Fin 4

def label (d : Dir) (p : Point) : Fin 3 :=
  if d = 0 then p.1 else if d = 1 then p.2
  else if d = 2 then p.1 + p.2 else p.1 - p.2

def inc (d : Dir) (p q : Point) : ℤ :=
  if label d p = label d q then 1 else 0

def line (a : Point → ℤ) (d : Dir) (p : Point) : ℤ :=
  ∑ q, inc d p q * a q

def uniform (a : Point → ℤ) (d : Dir) : Prop :=
  ∀ p q, line a d p = line a d q

private theorem incidence : ∀ p q : Point,
    ∑ d : Dir, inc d p q = 1 + (if p = q then 3 else 0) := by
  decide +kernel

private theorem meet : ∀ d e : Dir, d ≠ e → ∀ p q : Point,
    ∃ r : Point, label d r = label d q ∧ label e r = label e p := by
  decide +kernel

private theorem same_line (a : Point → ℤ) (d : Dir) (p q : Point)
    (h : label d p = label d q) : line a d p = line a d q := by
  simp only [line, inc, h]

theorem count (a : Point → ℤ) (p : Point) :
    ∑ d, line a d p = (∑ q, a q) + 3 * a p := by
  unfold line
  rw [sum_comm]
  simp_rw [← sum_mul, incidence, add_mul, one_mul, ite_mul, zero_mul]
  rw [sum_add_distrib]
  simp

private theorem remaining (a : Point → ℤ) (d : Dir) (p q : Point)
    (h : ∀ e, e ≠ d → line a e p = line a e q) :
    line a d p - line a d q = 3 * (a p - a q) := by
  have only : (∑ e, (line a e p - line a e q)) = line a d p - line a d q := by
    apply sum_eq_single d
    · intro e _ hd
      exact sub_eq_zero.mpr (h e hd)
    · simp
  rw [sum_sub_distrib, count, count] at only
  omega

/-- Three directions with uniform sums imply invariance in the fourth. -/
theorem invariance (a : Point → ℤ) (d : Dir)
    (h : ∀ e, e ≠ d → uniform a e) (p q : Point)
    (he : label d p = label d q) : a p = a q := by
  have h₁ := remaining a d p q (fun e ne => h e ne p q)
  have h₂ := same_line a d p q he
  omega

/-- Two directions with uniform sums give ternary divisibility in
both remaining directions, which can be chosen in either order. -/
theorem divisible (a : Point → ℤ) (d e : Dir) (hne : d ≠ e)
    (h : ∀ k, k ≠ d → k ≠ e → uniform a k) (p q : Point) :
    3 ∣ line a d p - line a d q := by
  obtain ⟨r,hd,he⟩ := meet d e hne p q
  rw [← same_line a d r q hd]
  refine ⟨a p - a r, remaining a d p r ?_⟩
  intro k hk
  by_cases hk' : k = e
  · subst k
    exact same_line a e p r he.symm
  · exact h k hk hk' p r

/-- Passing to thirds of the differences covers the smaller box.
The representatives can be chosen by integer division. -/
theorem smaller_box (v x y z : ℤ) (hx : 0 ≤ x ∧ x ≤ 3*v)
    (hy : 0 ≤ y ∧ y ≤ 3*v) (hz : 0 ≤ z ∧ z ≤ 3*v)
    (h₁ : 3 ∣ x - z) (h₂ : 3 ∣ y - z) :
    ∃ i j k : ℤ, 0 ≤ i ∧ i ≤ v ∧ 0 ≤ j ∧ j ≤ v ∧ 0 ≤ k ∧ k ≤ v ∧
      x - z = 3*(i - k) ∧ y - z = 3*(j - k) := by
  refine ⟨x/3,y/3,z/3,?_⟩
  omega

end Legendre.Plane
