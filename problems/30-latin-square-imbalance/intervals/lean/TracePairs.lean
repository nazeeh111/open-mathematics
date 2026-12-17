import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Paired trace coordinates

The statement is over a field with an involution. In the application
σ is the q-th power map on the field of q² elements. The second
coordinate is the trace after multiplication by a shift ratio c.
-/

namespace Balance.TracePairs
variable {K : Type*} [Field K] (σ : K →+* K)

def tr (x : K) : K := x + σ x

theorem fixed (hi : Function.Involutive σ) (x : K) :
    σ (tr σ x) = tr σ x := by
  simp only [tr, map_add, hi x, add_comm (σ x) x]

theorem unique {c : K} (hc : c ≠ σ c) {x y : K}
    (h₁ : tr σ x = tr σ y) (h₂ : tr σ (c*x) = tr σ (c*y)) : x = y := by
  simp only [tr,map_mul] at h₁ h₂
  have eq : (c-σ c)*(x-y) = 0 := by
    linear_combination h₂ - (σ c) * h₁
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hc))

theorem pair (hi : Function.Involutive σ) {c : K} (hc : c ≠ σ c)
    {a b : K} (ha : σ a = a) (hb : σ b = b) :
    ∃! x : K, tr σ x = a ∧ tr σ (c*x) = b := by
  let x := (b-σ c*a) / (c-σ c)
  have hx : σ x = (b-c*a)/(σ c-c) := by
    simp only [x, map_div₀, map_sub, map_mul, hi c, ha, hb]
  have h : tr σ x = a ∧ tr σ (c*x) = b := by
    rw [show tr σ x = x+σ x from rfl, show tr σ (c*x) = c*x+σ (c*x) from rfl,
      map_mul, hx, show σ c - c = -(c-σ c) from (neg_sub _ _).symm, div_neg]
    have nz := sub_ne_zero.mpr hc
    dsimp [x]
    constructor <;> field_simp <;> ring
  exact ⟨x,h,fun _ z => unique σ hc (z.1.trans h.1.symm) (z.2.trans h.2.symm)⟩

/-- A complete list of nonzero inputs omits just the all-zero pair.
    Every other pair of fixed-field digits occurs exactly once. -/
theorem punctured {ι : Type*} (orbit : ι ≃ {x : K // x ≠ 0})
    (hi : Function.Involutive σ) {c : K} (hc : c ≠ σ c)
    {a b : K} (ha : σ a = a) (hb : σ b = b) :
    (∃! i, tr σ (orbit i).val = a ∧ tr σ (c * (orbit i).val) = b) ↔
      (a,b) ≠ (0,0) := by
  constructor
  · rintro ⟨i,⟨h₁,h₂⟩,_⟩ hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    have h : (orbit i).val = 0 :=
      unique σ hc (by simpa [tr] using h₁) (by simpa [tr] using h₂)
    exact (orbit i).property h
  · intro hn
    obtain ⟨x,hx,un⟩ := pair σ hi hc ha hb
    have h0 : x ≠ 0 := by
      rintro rfl
      apply hn
      simp only [tr, mul_zero, map_zero, add_zero] at hx
      exact Prod.ext hx.1.symm hx.2.symm
    let z : {v : K // v ≠ 0} := ⟨x,h0⟩
    refine ⟨orbit.symm z,?_,?_⟩
    · dsimp only
      rw [orbit.apply_symm_apply]
      exact hx
    · intro i h
      apply orbit.injective
      rw [orbit.apply_symm_apply]
      exact Subtype.ext (un _ h)

/-- Combining the between-group center sum and the within-group sum.
    The variables times three avoid fractions. D is the weighted sum
    of type distances. W is the sum of cubed group sizes. -/
theorem center_cancel (q W D : ℤ)
    (h : 3*D - W*q^2 = -2*q*(q-1)^2) :
    4*(q^2*(q*(q^3-q) - 3*(q-1) - q*(W-(q-1))) + 3*q*D)
       = (2*q*(q^2-1))^2 := by
  linear_combination 4*q*h

/-- The coefficient of the large insertion decreases the half-distance
    when 0 < u < 2(q-1). Here u counts the nonzero digits in the prefix. -/
theorem height_coefficient (q u : ℤ) :
    let y₀ := 2*q*(q-1)
    let y := y₀+2*q^2*u
    let c := 2*q*(u^2+2*u)
    let c₀ := 2*q*u
    4*((y-y₀)*c₀-y₀*c) = -16*q^2*u*(2*(q-1)-u) := by
  dsimp only
  ring

end Balance.TracePairs
