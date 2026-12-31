import Legendre

/-!
Evaluate the equations at a character with values in a commutative ring.
The local test takes a residue map into a field with square-zero kernel.
The finite root, primality and enumeration checks are separate.
-/

namespace Legendre.LocalPower
open Finset

set_option maxHeartbeats 2000000

abbrev I := ZMod 333

def gap (a b : I → ℤ) (i : I) : ℤ := (a i - b i) / 2
def common (a b : I → ℤ) (i : I) : ℤ := (a i + b i) / 2

theorem reconstruct {a b : I → ℤ} (H : IsPair a b) (i : I) :
    a i = common a b i + gap a b i ∧ b i = common a b i - gap a b i := by
  rcases H.1 i with ⟨ha,hb⟩
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> norm_num [common,gap,ha,hb]

theorem half_corr {a b : I → ℤ} (H : IsPair a b) (s : I) :
    corr (gap a b) s + corr (common a b) s = (if s=0 then 334 else 0) - 1 := by
  have h : corr a s + corr b s =
      2 * (corr (gap a b) s + corr (common a b) s) := by
    unfold corr
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    have x := reconstruct H i
    have y := reconstruct H (i+s)
    conv_lhs =>
      rw [x.1, y.1, x.2, y.2]
    ring
  have k := pair_corr H s
  by_cases q : s = 0
  · rw [if_pos q] at k ⊢
    linarith
  · rw [if_neg q] at k ⊢
    linarith

variable {R : Type} [CommRing R]

def value (e : I → R) (v : I → ℤ) : R := ∑ i, (v i : R) * e i
def power (e : I → R) (v : I → ℤ) : R :=
  value (fun i => e (-i)) v * value e v

theorem transform (e : I → R) (add : ∀ i j, e (i+j) = e i * e j) (v : I → ℤ) :
    value e (corr v) = power e v := by
  calc
    _ = ∑ i, ∑ s, ((v i : R) * v (i+s)) * e s := by
      rw [sum_comm]
      simp [value,corr,sum_mul]
    _ = ∑ i, ∑ j, ((v i : R) * e (-i)) * ((v j : R) * e j) := by
      apply sum_congr rfl
      intro i _
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ ?_
      intro s
      have h : e (-i) * e (i+s) = e s := by rw [← add]; simp
      change ((v i : R) * v (i+s)) * e s =
        ((v i : R) * e (-i)) * ((v (i+s) : R) * e (i+s))
      conv_lhs => rw [← h]
      ring
    _ = _ := by
      unfold power value
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]

theorem balance {a b : I → ℤ} (H : IsPair a b) (e : I → R)
    (unit : e 0 = 1) (add : ∀ i j, e (i+j) = e i * e j) (zero : ∑ i, e i = 0) :
    power e (gap a b) + power e (common a b) = 334 := by
  rw [← transform e add, ← transform e add]
  unfold value
  rw [← sum_add_distrib]
  calc
    _ = ∑ s, ((if s=0 then (334:R) else 0) * e s - e s) := by
      apply sum_congr rfl
      intro s _
      rw [← add_mul, ← Int.cast_add, half_corr H]
      by_cases h : s=0 <;> norm_num [h,sub_mul,unit]
    _ = 334 := by simp [sum_sub_distrib,ite_mul,unit,zero]

variable {F : Type} [Field F]

theorem flip (e : I → R) (π : R →+* F) (σ : F →+* F)
    (inv : ∀ i, π (e (-i)) = σ (π (e i))) (v : I → ℤ) :
    π (value (fun i => e (-i)) v) = σ (π (value e v)) := by
  simp [value,map_sum,inv]

theorem vanishing (e : I → R) (π : R →+* F) (σ : F →+* F)
    (inv : ∀ i, π (e (-i)) = σ (π (e i)))
    (nil : ∀ x y, π x = 0 → π y = 0 → x*y=0)
    (v : I → ℤ) (h : π (power e v) = 0) : power e v = 0 := by
  have f := flip e π σ inv v
  unfold power at h ⊢
  rw [map_mul, f] at h
  have k : π (value e v) = 0 := by
    rcases mul_eq_zero.mp h with r|r
    · by_contra hn
      have t : σ (π (value e v)) * σ ((π (value e v))⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hn, map_one]
      rw [r, zero_mul] at t
      exact zero_ne_one t
    · exact r
  exact nil _ _ (by rw [f,k,map_zero]) k

theorem obstruction {a b : I → ℤ} (H : IsPair a b) (e : I → R)
    (unit : e 0 = 1) (add : ∀ i j, e (i+j) = e i * e j) (zero : ∑ i, e i = 0)
    (π : R →+* F) (σ : F →+* F) (inv : ∀ i, π (e (-i)) = σ (π (e i)))
    (nil : ∀ x y, π x = 0 → π y = 0 → x*y=0)
    (small : π (334 - power e (gap a b)) = 0) :
    334 - power e (gap a b) = 0 := by
  have h : 334 - power e (gap a b) = power e (common a b) :=
    sub_eq_iff_eq_add'.mpr (balance H e unit add zero).symm
  rw [h] at small ⊢
  exact vanishing e π σ inv nil _ small

end Legendre.LocalPower
