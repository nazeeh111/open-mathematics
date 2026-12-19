import Sharp.Priced
import Sharp.Reduction

/-!
# The logarithmic bound for finite abelian coset covers
-/

namespace AJT.Cosets
open Finset

variable {G I : Type} [AddCommGroup G] [Finite G] [Fintype I]

private lemma prime_image (p : ℕ) [Fact p.Prime] (H : I → AddSubgroup G)
    (a : I → G) (cov : Cover H a)
    (f : I → G →+ ZMod p) (ker : ∀ i x, x ∈ H i ↔ f i x = 0) :
    Nat.card G ≤ price (Fintype.card I) * Nat.card (Core H) := by
  classical
  let v : G →+ (I → ZMod p) :=
    { toFun := fun x i => f i x
      map_zero' := by funext i; simp
      map_add' := by intro x y; funext i; simp }
  let X : Submodule (ZMod p) (I → ZMod p) :=
    { carrier := Set.range v
      zero_mem' := ⟨0,v.map_zero⟩
      add_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨x+y,v.map_add _ _⟩
      smul_mem' := by
        rintro c _ ⟨x,rfl⟩
        refine ⟨c.val • x,?_⟩
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] }
  let L (i : I) : X →ₗ[ZMod p] ZMod p :=
    { toFun := fun x => x.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let u (x : G) : X := ⟨v x,x,rfl⟩
  let b (i : I) := f i (a i)
  have sur : Function.Surjective u := by
    intro t
    obtain ⟨x,hx⟩ := t.property
    exact ⟨x,Subtype.ext hx⟩
  have test (i : I) (x : G) : L i (u x) = b i ↔ InCoset H a i x := by
    change f i x = f i (a i) ↔ x - a i ∈ H i
    rw [ker,map_sub,sub_eq_zero]
  have covers (x : X) : ∃ i, L i x = b i := by
    obtain ⟨y,rfl⟩ := sur x
    obtain ⟨i,e⟩ := cov.1 y
    exact ⟨i,(test _ _).mpr e⟩
  have priv (i : I) : ∃ y, L i y = b i ∧ ∀ j, j ≠ i → L j y ≠ b j := by
    obtain ⟨y,h,more⟩ := cov.2 i
    exact ⟨u y,(test _ _).mpr h,fun j ne e => more j ne ((test _ _).mp e)⟩
  have sep (x : X) (h : ∀ i, L i x = 0) : x = 0 := Subtype.ext (funext h)
  haveI : Fintype X := Fintype.ofFinite X
  have small : Nat.card X ≤ price (Fintype.card I) := by
    rw [Nat.card_eq_fintype_card]
    exact AJT.Weights.Path.Sharp.priced L b sep covers priv
  choose lift hlift using sur
  have res (x : G) : x - lift (u x) ∈ Core H := by
    apply mem_core.mpr
    intro i
    rw [ker,map_sub,sub_eq_zero]
    exact congrArg (fun t : X => t.val i) (hlift (u x)).symm
  let g (x : G) : X × ↥(Core H) := (u x,⟨x - lift (u x),res x⟩)
  have inj : Function.Injective g := by
    intro x y e
    have eq : u x = u y := congrArg Prod.fst e
    have h : x - lift (u x) = y - lift (u y) :=
      congrArg (fun z : X × ↥(Core H) => z.2.val) e
    rw [eq] at h
    exact sub_left_inj.mp h
  apply (size_le g inj).trans
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_right _ small

lemma prime_estimate : PrimeEstimate := by
  intro G' I' _ _ _ H a cov size all
  choose p hp f ker using all
  obtain ⟨i,_⟩ := cov.1 0
  have same (j : I') : ∃ l : G' →+ ZMod (p i), ∀ x, x ∈ H j ↔ l x = 0 := by
    rw [one_prime cov p hp f ker i j]
    exact ⟨f j,ker j⟩
  choose q hq using same
  haveI : Fact (p i).Prime := ⟨hp i⟩
  exact prime_image _ H a cov q hq

/-- A bound with no assumption on the coset indices or the exponent of the group. -/
theorem with_price (H : I → AddSubgroup G) (a : I → G)
    (cover : ∀ x, ∃ i, x-a i ∈ H i)
    (privatePoint : ∀ i, ∃ x, x-a i ∈ H i ∧ ∀ j, j ≠ i → x-a j ∉ H j) :
    Nat.card G ≤ price (Fintype.card I) * Nat.card (↥(⨅ i, H i)) :=
  of_prime_case prime_estimate H a ⟨cover,privatePoint⟩

theorem coset_bound (H : I → AddSubgroup G) (a : I → G)
    (cover : ∀ x, ∃ i, x-a i ∈ H i)
    (privatePoint : ∀ i, ∃ x, x-a i ∈ H i ∧ ∀ j, j ≠ i → x-a j ∉ H j) :
    Nat.card G ≤ max (2^(Fintype.card I-1)) (3^(Fintype.card I-2)) *
      Nat.card (↥(⨅ i, H i)) :=
  (with_price H a cover privatePoint).trans (Nat.mul_le_mul_right _ (price_upper _))

theorem coset_strict (H : I → AddSubgroup G) (a : I → G)
    (cover : ∀ x, ∃ i, x-a i ∈ H i)
    (privatePoint : ∀ i, ∃ x, x-a i ∈ H i ∧ ∀ j, j ≠ i → x-a j ∉ H j)
    (large : 5 ≤ Fintype.card I) :
    Nat.card G < 3^(Fintype.card I-2) * Nat.card (↥(⨅ i, H i)) :=
  (with_price H a cover privatePoint).trans_lt
    (Nat.mul_lt_mul_of_pos_right (price_strict large) Nat.card_pos)

theorem trivial_intersection (H : I → AddSubgroup G) (a : I → G)
    (cover : ∀ x, ∃ i, x-a i ∈ H i)
    (privatePoint : ∀ i, ∃ x, x-a i ∈ H i ∧ ∀ j, j ≠ i → x-a j ∉ H j)
    (trivialH : (⨅ i, H i) = ⊥) :
    Nat.card G ≤ max (2^(Fintype.card I-1)) (3^(Fintype.card I-2)) := by
  have h := coset_bound H a cover privatePoint
  rw [trivialH] at h
  simpa using h

theorem subgroup_bound (H : I → AddSubgroup G)
    (cover : ∀ x, ∃ i, x ∈ H i)
    (privatePoint : ∀ i, ∃ x, x ∈ H i ∧ ∀ j, j ≠ i → x ∉ H j)
    (trivialH : (⨅ i, H i) = ⊥) :
    Nat.card G ≤ max (2^(Fintype.card I-1)) (3^(Fintype.card I-2)) :=
  trivial_intersection H (fun _ => 0) (by simpa using cover) (by simpa using privatePoint)
    trivialH

#print axioms coset_bound
#print axioms coset_strict
#print axioms subgroup_bound
#print axioms trivial_intersection
end AJT.Cosets
