import Counterexample

/-!
The exact maximum exponent attained by a pair in the displayed example
is 120. The pair consists of the second generator preceded by the square
of the first, and the third generator.
-/

namespace Kourovka2049
open AffineVoltage AffineRank PlaneReduction

noncomputable section

set_option maxRecDepth 5000

def mixed : E := (lift 0)^2 * lift 1

theorem mixed_image : π mixed = letter 1 := by
  rw [mixed,map_mul,map_pow,project,project,sl_one_square _ rfl,one_mul]

private theorem low_product (x y : T b) :
    low (x*y).scalar = low x.scalar + low y.scalar := by
  simpa using (path_coordinates [x,y]).2

private theorem low_letter (j : Fin 3) (g : Q) :
    low ((generator c b j).fiber g).scalar = c g j :=
  (by decide : ∀ z : ZMod 4, low (z.val : ZMod 8) = z) _

private theorem mixed_scalar (g : Q) :
    low (mixed.val.fiber g).scalar = c g 0 + c (g*letter 0) 0 + c g 1 := by
  change low (((generator c b 0)^2 * generator c b 1).fiber g).scalar = _
  have q : ((generator c b 0)^2).base = 1 := by
    rw [Bundle.base_pow]
    exact sl_one_square _ rfl
  rw [Bundle.fiber_mul,low_product,q,mul_one,pow_two,Bundle.fiber_mul,low_product,
    low_letter,low_letter,low_letter]
  rfl

private theorem cube_odd :
    (low (((mixed^3 : E).val).fiber 1).scalar).val % 2 = 1 := by
  rw [show (mixed^3 : E).val = mixed.val^3 from map_pow (generated c b).subtype mixed _]
  have h : mixed.val.base = letter 1 := mixed_image
  rw [pow_succ,pow_two,Bundle.fiber_mul,low_product,Bundle.fiber_mul,low_product,
    Bundle.base_mul,h,one_mul,one_mul,mixed_scalar,mixed_scalar,mixed_scalar]
  decide +kernel

theorem mixed_cube_order : orderOf (mixed^3) = 8 := by
  have ker : mixed^3 ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_pow,mixed_image]
    simpa only [project,order_three] using (orderOf_dvd_iff_pow_eq_one.mp
      (show orderOf (π (lift 1)) ∣ 3 by rw [order_three]))
  change orderOf (mixed^3) = 2^(2+1)
  apply orderOf_eq_prime_pow _ (kernel_eight _ ker)
  intro h
  let z : T b := (mixed^3 : E).val.fiber 1
  have he : z^4 = 1 := by
    have e := congrArg (fun w : E => w.val.fiber 1) h
    change (((mixed^3 : E).val^4).fiber 1) = 1 at e
    rw [Bundle.fiber_pow _ (show (mixed^3 : E).val.base = 1 from ker)] at e
    exact e
  have sq : z^2 = ⟨0,twice (low z.scalar + pairCost (form b z.bits z.bits))⟩ := by
    simpa using path_square [z]
  rw [show (4 : ℕ)=2*2 by decide,pow_mul,sq,scalar_pow] at he
  have odd : ∀ (s : ZMod 4) (u : ZMod 2), s.val % 2 = 1 →
      (2 : ℕ) • twice (s + pairCost u) ≠ 0 := by decide
  exact odd (low z.scalar) (form b z.bits z.bits) cube_odd (congrArg Label.scalar he)

theorem pair_upper (x y : E) :
    Monoid.exponent (Subgroup.closure ({x,y} : Set E)) ≤ 120 := by
  let H := Subgroup.closure ({x,y} : Set E)
  have lt : Monoid.exponent H < 240 := pair_strict x y
  have div := Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective
  rw [exponent] at div
  obtain ⟨k,hk⟩ := div
  have hk' : 2 ≤ k := by
    by_contra! hz
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl|rfl
    · simp at hk
    · simp at hk
      omega
  have := Nat.mul_le_mul_left (Monoid.exponent H) hk'
  change Monoid.exponent H ≤ 120
  omega

theorem mixed_pair_exponent :
    Monoid.exponent (Subgroup.closure ({mixed,lift 2} : Set E)) = 120 := by
  let H := Subgroup.closure ({mixed,lift 2} : Set E)
  let x : H := ⟨mixed, Subgroup.subset_closure (by simp)⟩
  let y : H := ⟨lift 2, Subgroup.subset_closure (by simp)⟩
  have d3 : (3:ℕ) ∣ Monoid.exponent H := by
    have h : orderOf ((π.comp H.subtype) x) ∣ Monoid.exponent H :=
      dvd_trans (orderOf_map_dvd _ _) (Monoid.order_dvd_exponent _)
    change orderOf (π mixed) ∣ Monoid.exponent H at h
    rw [mixed_image, ←project, order_three] at h
    exact h
  have d5 : (5:ℕ) ∣ Monoid.exponent H := by
    have h : orderOf ((π.comp H.subtype) y) ∣ Monoid.exponent H :=
      dvd_trans (orderOf_map_dvd _ _) (Monoid.order_dvd_exponent _)
    change orderOf (π (lift 2)) ∣ Monoid.exponent H at h
    rwa [order_five] at h
  have d8 : (8:ℕ) ∣ Monoid.exponent H := by
    have h : orderOf (H.subtype (x^3)) ∣ Monoid.exponent H :=
      dvd_trans (orderOf_map_dvd _ _) (Monoid.order_dvd_exponent _)
    rw [map_pow] at h
    change orderOf (mixed^3) ∣ Monoid.exponent H at h
    rwa [mixed_cube_order] at h
  have d : 120 ∣ Monoid.exponent H := Nat.lcm_dvd d8 (Nat.lcm_dvd d3 d5)
  have ub : Monoid.exponent H ≤ 120 := pair_upper _ _
  have nz : Monoid.exponent H ≠ 0 := by
    have div := Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective
    rw [exponent] at div
    intro he
    rw [he] at div
    exact (by decide : ¬0 ∣ 240) div
  change Monoid.exponent H = 120
  exact Nat.le_antisymm ub (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)

#print axioms pair_upper
#print axioms mixed_pair_exponent

end
end Kourovka2049
