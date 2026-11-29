import Mathlib.GroupTheory.Exponent

namespace SubdirectExponent

variable {G L H : Type*} [Group G] [Group L] [Group H]

/-- A subgroup which realizes the exponent in each separating coordinate
realizes the ambient exponent. The coordinate images may be proper. -/
theorem of_coordinate_exponents {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)]
    (f : ∀ i, G →* M i) (U : Subgroup G)
    (separate : ∀ x y : G, (∀ i, f i x = f i y) → x = y)
    (full : ∀ i, Monoid.exponent (U.map (f i)) = Monoid.exponent (M i)) :
    Monoid.exponent U = Monoid.exponent G := by
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_monoidHom U.subtype Subtype.val_injective)
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro x
  apply separate
  intro i
  have hd := MonoidHom.exponent_dvd ((f i).subgroupMap_surjective U)
  rw [full i] at hd
  rw [map_pow, map_one]
  exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hd (f i x)

private theorem factor_dvd {K : Type*} [Group K] (h : G →* K) (a b : G)
    (gen : Subgroup.closure ({h a,h b} : Set K) = ⊤) :
    Monoid.exponent K ∣ Monoid.exponent (Subgroup.closure ({a,b} : Set G)) := by
  let U := Subgroup.closure ({a,b} : Set G)
  have mapped : U.map h = ⊤ := by
    change (Subgroup.closure ({a,b} : Set G)).map h = ⊤
    rw [h.map_closure, Set.image_pair, gen]
  have hd := MonoidHom.exponent_dvd (h.subgroupMap_surjective U)
  rw [mapped, Subgroup.exponent_top] at hd
  exact hd

/-- The pair-generated subgroup has exponent exp(G) when the two projections
are jointly injective and both image pairs generate their factor groups. -/
theorem of_generating_image_pairs (f : G →* L) (g : G →* H) (a b : G)
    (joint : Function.Injective (fun x : G => (f x, g x)))
    (left : Subgroup.closure ({f a, f b} : Set L) = ⊤)
    (right : Subgroup.closure ({g a, g b} : Set H) = ⊤) :
    Monoid.exponent (Subgroup.closure ({a,b} : Set G)) = Monoid.exponent G := by
  let U := Subgroup.closure ({a,b} : Set G)
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_monoidHom U.subtype Subtype.val_injective)
  have hd := Monoid.exponent_dvd_of_monoidHom (f.prod g) joint
  rw [Monoid.exponent_prod] at hd
  exact dvd_trans hd (Nat.lcm_dvd (factor_dvd f a b left) (factor_dvd g a b right))

#print axioms of_coordinate_exponents
#print axioms of_generating_image_pairs
end SubdirectExponent
