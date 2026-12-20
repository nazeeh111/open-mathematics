import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bound from the two slopes for column samples of different sizes.
All parameters are integers. The admissible cost of an increment g is
any nonnegative t with t + b*g divisible by a. -/
namespace PalletLoading.Slopes
open Finset

variable {a b j r M : ℤ}

/-- r is the least admissible cost, attained at increment j.
The statement also allows b to be negative. -/
structure Minimum (a b M j r : ℤ) : Prop where
  pos : 0 < j
  lim : j ≤ M
  nonneg : 0 ≤ r
  divides : a ∣ r + b*j
  least : ∀ g t : ℤ, 0 < g → g ≤ M → 0 ≤ t → a ∣ t+b*g → r ≤ t

theorem ratio (p : Minimum a b M j r) {g t : ℤ}
    (lim : g ≤ M) (ht : 0 ≤ t) (div : a ∣ t+b*g) : r*g ≤ j*t := by
  have h := p.pos
  have n := p.nonneg
  by_cases hg : g ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos n hg).trans (mul_nonneg h.le ht)
  have minor := p.least g t (by omega) lim ht div
  by_cases e : g ≤ j
  · calc
      _ ≤ r*j := mul_le_mul_of_nonneg_left e n
      _ = j*r := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left minor h.le
  have sub : a ∣ (t-r)+b*(g-j) := by
    rw [show (t-r)+b*(g-j) = (t+b*g)-(r+b*j) by ring]
    exact dvd_sub div p.divides
  have recStep := ratio p (g:=g-j) (t:=t-r) (by omega) (by omega) sub
  linarith
termination_by g.toNat
decreasing_by omega

theorem sum_ratio {ι : Type} (p : Minimum a b M j r) (I : Finset ι)
    (g t : ι → ℤ) (ok : ∀ x ∈ I, g x ≤ M ∧ 0 ≤ t x ∧ a ∣ t x + b*g x) :
    r * (∑ x ∈ I, g x) ≤ j * (∑ x ∈ I, t x) := by
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun x hx => ratio p (ok x hx).1 (ok x hx).2.1 (ok x hx).2.2

/-- The two samples can have different lengths. With the negative sign,
the special sample has increment sum smaller by m and loss larger by F.
No assumption of strictly minimal F or a prescribed determinant is needed. -/
theorem sample_bound {ι κ : Type} {m F β k z L τ : ℤ}
    (positive : Minimum a b (m-1) z τ) (negative : Minimum a (-b) β k L)
    (I : Finset ι) (J : Finset κ) (g t : ι → ℤ) (h u : κ → ℤ)
    (ord : ∀ x ∈ I, g x ≤ m-1 ∧ 0 ≤ t x ∧ a ∣ t x + b*g x)
    (spec : ∀ x ∈ J, -β ≤ h x ∧ 0 ≤ u x ∧ a ∣ u x + b*h x)
    (dg : (∑ x ∈ J, h x) = (∑ x ∈ I, g x)-m)
    (dt : (∑ x ∈ J, u x) = (∑ x ∈ I, t x)+F) :
    τ*(m*L-k*F) ≤ (z*L+k*τ)*(∑ x ∈ I, t x) := by
  have o := sum_ratio positive I g t ord
  have other : ∀ x ∈ J, -h x ≤ β ∧ 0 ≤ u x ∧ a ∣ u x + (-b)*(-h x) := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := spec x hx
    exact ⟨by omega,h2,by simpa only [neg_mul_neg] using h3⟩
  have s := sum_ratio negative J (fun x => -h x) u other
  rw [sum_neg_distrib,dg,dt] at s
  linarith only [mul_le_mul_of_nonneg_left o negative.nonneg,
    mul_le_mul_of_nonneg_left s positive.nonneg]

#print axioms sample_bound
end PalletLoading.Slopes
