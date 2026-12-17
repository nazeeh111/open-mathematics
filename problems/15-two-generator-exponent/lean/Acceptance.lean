import MinimalExponent
import ShortPowers

/-! Downstream statement checks. No upstream conjecture file is imported. -/

theorem no_full_exponent_pair :
    ¬ (∀ (G : Type) (_ : Group G), Finite G →
      ∃ x y : G, Monoid.exponent (Subgroup.closure {x,y}) = Monoid.exponent G) :=
  Kourovka2049.negative

theorem exponent_240_counterexample :
    ∃ (G : Type) (_ : Group G), Finite G ∧ Monoid.exponent G = 240 ∧
      (∃ x y z : G, Subgroup.closure ({x,y,z} : Set G) = ⊤) ∧
      ∀ a b : G, Monoid.exponent (Subgroup.closure {a,b}) < 240 :=
  ⟨Kourovka2049.E, inferInstance, Kourovka2049.headline⟩

theorem no_internal_witness :
    ¬ (∀ (G : Type) (_ : Group G), Finite G →
      ∃ H : Subgroup G, Monoid.exponent H = Monoid.exponent G ∧
        ∃ x y : H, Subgroup.closure ({x,y} : Set H) = ⊤) := by
  intro h
  obtain ⟨H,he,x,y,hxy⟩ := h Kourovka2049.E inferInstance inferInstance
  exact (Kourovka2049.internal_pair_bound H x y hxy).ne he

theorem exact_pair_maximum :
    ∃ (G : Type) (_ : Group G), Finite G ∧ Monoid.exponent G = 240 ∧
      (∃ x y z : G, Subgroup.closure ({x,y,z} : Set G) = ⊤) ∧
      (∀ a b : G, Monoid.exponent (Subgroup.closure {a,b}) ≤ 120) ∧
      ∃ u v : G, Monoid.exponent (Subgroup.closure {u,v}) = 120 :=
  ⟨Kourovka2049.E, inferInstance, inferInstance, Kourovka2049.exponent,
    Kourovka2049.headline.2.2.1, Kourovka2049.pair_upper,
    _, _, Kourovka2049.mixed_pair_exponent⟩

theorem minimal_group_of_rank_three :
    ∃ (G : Type) (_ : Group G), Finite G ∧ Monoid.exponent G = 240 ∧
      (∀ H : Subgroup G, H ≠ ⊤ → Monoid.exponent H < 240) ∧
      (∀ a b : G, Subgroup.closure ({a,b} : Set G) ≠ ⊤) ∧
      (∃ x y z : G, orderOf x = 16 ∧ orderOf y = 3 ∧ orderOf z = 5) ∧
      ∀ x y z : G, orderOf x = 16 → orderOf y = 3 → orderOf z = 5 →
        Subgroup.closure ({x,y,z} : Set G) = ⊤ := by
  obtain ⟨H,h⟩ := Kourovka2049.minimal_exponent_example
  exact ⟨H, inferInstance, inferInstance, h⟩

#print axioms no_full_exponent_pair
#print axioms exponent_240_counterexample
#print axioms no_internal_witness
#print axioms exact_pair_maximum
#print axioms minimal_group_of_rank_three
