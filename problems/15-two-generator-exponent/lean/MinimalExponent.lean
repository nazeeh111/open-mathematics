import PairMaximum

/-!
A consequence for minimal-exponent groups, in the terminology of
Detomi, Lucchini and Roney-Dougal. This step uses only the existence of
the finite example and the order-extraction argument.
-/

namespace Kourovka2049
open ExponentObstruction

private theorem minimal_subgroup :
    ∃ H : Subgroup E, Monoid.exponent H = 240 ∧
      ∀ K : Subgroup H, Monoid.exponent K = 240 → K = ⊤ := by
  let S := {H : Subgroup E | Monoid.exponent H = 240}
  haveI : Finite (Subgroup E) :=
    Finite.of_injective (fun H : Subgroup E => (H : Set E)) SetLike.coe_injective
  have member : (⊤ : Subgroup E) ∈ S := Subgroup.exponent_top.trans exponent
  obtain ⟨H,hH,minimal⟩ := Set.Finite.exists_minimal_wrt id S S.toFinite ⟨_,member⟩
  refine ⟨H,hH,?_⟩
  intro K hK
  have full : K.map H.subtype ∈ S :=
    (Monoid.exponent_eq_of_mulEquiv
      (K.equivMapOfInjective H.subtype H.subtype_injective)).symm.trans hK
  have le : K.map H.subtype ≤ H := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have he : H = K.map H.subtype := minimal _ full le
  apply Subgroup.map_injective H.subtype_injective
  rw [←MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact he.symm

private theorem generate_by_orders (H : Subgroup E) (hH : Monoid.exponent H = 240)
    (hm : ∀ K : Subgroup H, Monoid.exponent K = 240 → K = ⊤)
    (x y z : H) (hx : orderOf x = 16) (hy : orderOf y = 3) (hz : orderOf z = 5) :
    Subgroup.closure ({x,y,z} : Set H) = ⊤ := by
  let K := Subgroup.closure ({x,y,z} : Set H)
  have divides (a : H) (ha : a ∈ K) : orderOf a ∣ Monoid.exponent K :=
    orderOf_dvd_of_pow_eq_one (Subgroup.pow_exponent_eq_one ha)
  have x16 := divides x (Subgroup.subset_closure (by simp))
  have y3 := divides y (Subgroup.subset_closure (by simp))
  have z5 := divides z (Subgroup.subset_closure (by simp))
  rw [hx] at x16
  rw [hy] at y3
  rw [hz] at z5
  have upper := Monoid.exponent_dvd_of_monoidHom K.subtype K.subtype_injective
  rw [hH] at upper
  exact hm K (Nat.dvd_antisymm upper (Nat.lcm_dvd x16 (Nat.lcm_dvd y3 z5)))

theorem minimal_exponent_example :
    ∃ H : Subgroup E, Monoid.exponent H = 240 ∧
      (∀ K : Subgroup H, K ≠ ⊤ → Monoid.exponent K < 240) ∧
      (∀ a b : H, Subgroup.closure ({a,b} : Set H) ≠ ⊤) ∧
      (∃ x y z : H, orderOf x = 16 ∧ orderOf y = 3 ∧ orderOf z = 5) ∧
      ∀ x y z : H, orderOf x = 16 → orderOf y = 3 → orderOf z = 5 →
        Subgroup.closure ({x,y,z} : Set H) = ⊤ := by
  obtain ⟨H,hH,hm⟩ := minimal_subgroup
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := orders_of_exponent_240 H hH
  refine ⟨H,hH,?_,?_,⟨x,y,z,hx,hy,hz⟩,generate_by_orders H hH hm⟩
  · intro K ne
    have d := Monoid.exponent_dvd_of_monoidHom K.subtype K.subtype_injective
    rw [hH] at d
    exact lt_of_le_of_ne (Nat.le_of_dvd (by decide) d) (fun h => ne (hm K h))
  · intro a b eq
    exact (internal_pair_bound H a b eq).ne (hH.trans exponent.symm)

#print axioms minimal_exponent_example

end Kourovka2049
