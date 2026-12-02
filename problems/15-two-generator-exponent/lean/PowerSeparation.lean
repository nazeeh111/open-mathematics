import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! Eighth-power separation by a character defined on a subgroup. -/
namespace PowerSeparation

variable {P Q A : Type*} [Group P] [Group Q] [Group A]

def badPowers (π : P →* Q) (bad : Set Q) : Set P :=
  {v | ∃ u : P, π u ∈ bad ∧ u ^ 8 = v}

abbrev relations (π : P →* Q) (bad : Set Q) : Subgroup P :=
  Subgroup.normalClosure (badPowers π bad)

theorem relations_le_kernel (π : P →* Q) (bad : Set Q)
    (h₄ : ∀ q ∈ bad, q ^ 4 = 1) : relations π bad ≤ π.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨u, hu, rfl⟩
  change π (u ^ 8) = 1
  rw [map_pow, show (8 : ℕ) = 4 * 2 by decide, pow_mul, h₄ _ hu, one_pow]

theorem relations_le_character (π : P →* Q) (bad : Set Q)
    (hc : ∀ c q : Q, q ∈ bad → c * q * c⁻¹ ∈ bad)
    (D : Subgroup P) (χ : D →* A)
    (hD : ∀ u : P, π u ∈ bad → u ^ 8 ∈ D)
    (hχ : ∀ (u : P) (hu : π u ∈ bad), χ ⟨u ^ 8, hD u hu⟩ = 1) :
    relations π bad ≤ χ.ker.map D.subtype := by
  apply (Subgroup.closure_le _).mpr
  intro z hz
  obtain ⟨_, ⟨u, hu, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hz
  obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
  have hcu : π (c * u * c⁻¹) ∈ bad := by simpa using hc (π c) (π u) hu
  rw [← conj_pow]
  exact ⟨⟨_, hD _ hcu⟩, hχ _ hcu, rfl⟩

theorem target_survives (π : P →* Q) (bad : Set Q)
    (D : Subgroup P) (χ : D →* A) (hN : relations π bad ≤ χ.ker.map D.subtype)
    (x : P) (hx : x ^ 8 ∈ D) (detect : χ ⟨x ^ 8, hx⟩ ≠ 1) :
    (QuotientGroup.mk' (relations π bad) x) ^ 8 ≠ 1 := by
  intro h
  rw [← map_pow] at h
  obtain ⟨y, hy, hxy⟩ := hN ((QuotientGroup.eq_one_iff _).mp h)
  have ey : y = ⟨x ^ 8, hx⟩ := Subtype.ext hxy
  exact detect (ey ▸ hy)

def projection (π : P →* Q) (bad : Set Q) (h₄ : ∀ q ∈ bad, q ^ 4 = 1) :
    P ⧸ relations π bad →* Q :=
  QuotientGroup.lift _ π (relations_le_kernel π bad h₄)

theorem finite_quotient [Finite P] (π : P →* Q) (bad : Set Q) :
    Finite (P ⧸ relations π bad) := inferInstance

theorem projection_surjective (π : P →* Q) (bad : Set Q)
    (h₄ : ∀ q ∈ bad, q ^ 4 = 1) (hπ : Function.Surjective π) :
    Function.Surjective (projection π bad h₄) := by
  intro q
  obtain ⟨u, rfl⟩ := hπ q
  exact ⟨QuotientGroup.mk' _ u, rfl⟩

theorem quotient_bad_eighth (π : P →* Q) (bad : Set Q)
    (h₄ : ∀ q ∈ bad, q ^ 4 = 1) (z : P ⧸ relations π bad)
    (hz : projection π bad h₄ z ∈ bad) : z ^ 8 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ z
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (s := badPowers π bad) ⟨u, hz, rfl⟩)

theorem quotient_kernel_eighth (π : P →* Q) (bad : Set Q)
    (h₄ : ∀ q ∈ bad, q ^ 4 = 1) (hK : ∀ u ∈ π.ker, u ^ 8 = 1)
    (z : P ⧸ relations π bad) (hz : z ∈ (projection π bad h₄).ker) :
    z ^ 8 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ z
  rw [← map_pow, hK u hz, map_one]

theorem target_order_sixteen (π : P →* Q) (bad : Set Q)
    (hK : ∀ u ∈ π.ker, u ^ 8 = 1) (x : P) (hx : x ^ 2 ∈ π.ker)
    (survives : (QuotientGroup.mk' (relations π bad) x) ^ 8 ≠ 1) :
    orderOf (QuotientGroup.mk' (relations π bad) x) = 16 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 3) survives
  change (QuotientGroup.mk' _ x) ^ (2 * 8) = 1
  rw [← map_pow, pow_mul, hK _ hx, map_one]


/-- The quotient realizing all separation and projection properties simultaneously. -/
theorem finite_power_separation [Finite P] (π : P →* Q) (hπ : Function.Surjective π)
    (bad : Set Q) (hc : ∀ c q : Q, q ∈ bad → c * q * c⁻¹ ∈ bad)
    (h₄ : ∀ q ∈ bad, q ^ 4 = 1) (hK : ∀ u ∈ π.ker, u ^ 8 = 1)
    (D : Subgroup P) (χ : D →* A)
    (hD : ∀ u : P, π u ∈ bad → u ^ 8 ∈ D)
    (hχ : ∀ (u : P) (hu : π u ∈ bad), χ ⟨u ^ 8, hD u hu⟩ = 1)
    (x : P) (hx₂ : x ^ 2 ∈ π.ker) (hx₈ : x ^ 8 ∈ D)
    (detect : χ ⟨x ^ 8, hx₈⟩ ≠ 1) :
    Finite (P ⧸ relations π bad) ∧
    Function.Surjective (projection π bad h₄) ∧
    (∀ z ∈ (projection π bad h₄).ker, z ^ 8 = 1) ∧
    (∀ z, projection π bad h₄ z ∈ bad → z ^ 8 = 1) ∧
    orderOf (QuotientGroup.mk' (relations π bad) x) = 16 := by
  have hN := relations_le_character π bad hc D χ hD hχ
  have hs := target_survives π bad D χ hN x hx₈ detect
  exact ⟨finite_quotient π bad, projection_surjective π bad h₄ hπ,
    quotient_kernel_eighth π bad h₄ hK, quotient_bad_eighth π bad h₄,
    target_order_sixteen π bad hK x hx₂ hs⟩

end PowerSeparation
