import Acceptance
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

/-!
A downstream formulation of Lytkina's problem in mathlib notation.
The upper bound includes infinite candidates in its quantifiers.
-/

namespace UniversalInvolutionGroup.MathlibCheck

open ColourDescent

universe u

set_option exponentiation.threshold 300
set_option maxHeartbeats 900000

private def underlying (H : Type u) [Group H] : GroupLaws H where
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  assoc := mul_assoc
  oneMul := one_mul
  mulOne := mul_one
  invMul := inv_mul_cancel
  mulInv := mul_inv_cancel

private def witness : Group G4 where
  one := U.one
  mul := U.mul
  inv := U.inv
  mul_assoc := U.assoc
  one_mul := U.oneMul
  mul_one := U.mulOne
  inv_mul_cancel := U.invMul

attribute [local instance] witness

private theorem involution {H : Type u} [Group H] (a : H) :
    orderOf a = 2 ↔ a ≠ 1 ∧ a * a = 1 := by
  rw [orderOf_eq_prime_iff, pow_two, and_comm]

private theorem power4 {H : Type u} [Group H] (a : H) :
    a ^ 4 = fourth (· * ·) a := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
  rfl

private theorem generated {H : Type u} [Group H] {s : Fin 4 → H}
    (h : Subgroup.closure (Set.range s) = ⊤) : (underlying H).Generates s := by
  intro S closed contains x
  let K : Subgroup H := {
    carrier := {y | S y}
    one_mem' := closed.one
    mul_mem' := fun hy hz => closed.mul hy hz
    inv_mem' := fun hy => closed.inv hy }
  have hK : Subgroup.closure (Set.range s) ≤ K := by
    apply (Subgroup.closure_le K).mpr
    rintro _ ⟨i,rfl⟩
    exact contains i
  rw [h] at hK
  exact hK (Subgroup.mem_top x)

private theorem order_witness :
    Finite G4 ∧ Nat.card G4 = 2^268 := by
  let f : Fin (2^268) → G4 := fun i => PC.repr U PC.basis i.val
  have unique : ∀ x : G4, ∃ i, f i = x ∧ ∀ j, f j = x → j = i :=
    four_involution_order.{0}.2.2.1
  have surj : Function.Surjective f := fun y => by
    obtain ⟨i,hi,_⟩ := unique y
    exact ⟨i,hi⟩
  have inj : Function.Injective f := by
    intro i j h
    obtain ⟨k,_,hk⟩ := unique (f j)
    exact (hk i h).trans (hk j rfl).symm
  refine ⟨Finite.of_surjective f surj, ?_⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm).trans
    ((Nat.card_eq_fintype_card).trans (Fintype.card_fin _))

private theorem quotient {H : Type u} [Group H] (s : Fin 4 → H)
    (marks : ∀ i, orderOf (s i) = 2)
    (generates : Subgroup.closure (Set.range s) = ⊤)
    (law : ∀ x y : H, orderOf x = 2 → orderOf y = 2 → (x*y)^4 = 1) :
    ∃! f : G4 →* H, Function.Surjective f ∧ ∀ i, f (gen i) = s i := by
  have h : (underlying H).FourInvolutions s := by
    refine ⟨fun i => (involution _).mp (marks i), generated generates, ?_⟩
    intro x y hx hy _
    have r := law x y ((involution _).mpr hx) ((involution _).mpr hy)
    rw [power4] at r
    exact r
  obtain ⟨f,hf,onto,unique⟩ := universal_four (underlying H) s h
  let F : G4 →* H := { toFun := f, map_one' := hf.1, map_mul' := hf.2.2.1 }
  refine ⟨F, ⟨onto,hf.2.1⟩, ?_⟩
  intro g hg
  have eg : (fun x => g x) = f :=
    unique _ ⟨map_one g, hg.2, map_mul g, map_inv g⟩
  exact MonoidHom.ext (fun x => congrFun eg x)

/-- Exact order, attainment and the universal upper bound in the language of groups. -/
theorem answer :
    ∃ (G : Type) (_ : Group G) (g : Fin 4 → G),
      Function.Injective g ∧ (∀ i, orderOf (g i) = 2) ∧
      Subgroup.closure (Set.range g) = ⊤ ∧
      (∀ x y : G, orderOf x = 2 → orderOf y = 2 → (x*y)^4 = 1) ∧
      Finite G ∧ Nat.card G = 2^268 ∧
      ∀ (H : Type u) [Group H] (s : Fin 4 → H),
        (∀ i, orderOf (s i) = 2) → Subgroup.closure (Set.range s) = ⊤ →
        (∀ x y : H, orderOf x = 2 → orderOf y = 2 → (x*y)^4 = 1) →
        Finite H ∧ Nat.card H ∣ 2^268 ∧ Nat.card H ≤ 2^268 ∧
        ∃! f : G →* H, Function.Surjective f ∧ ∀ i, f (g i) = s i := by
  obtain ⟨marks,distinct,gen_all,law,_⟩ := Acceptance.attained
  obtain ⟨fin,card⟩ := order_witness
  refine ⟨G4, witness, gen, ?_, ?_, ?_, ?_, fin, card, ?_⟩
  · exact fun i j e => Classical.byContradiction (fun h => distinct i j h e)
  · exact fun i => (involution _).mpr (marks i)
  · let K : Subgroup G4 := Subgroup.closure (Set.range gen)
    apply top_unique
    intro x _
    exact gen_all (fun y => y ∈ K)
      ⟨K.one_mem, fun ht hs => K.mul_mem ht hs, fun ht => K.inv_mem ht⟩
      (fun i => Subgroup.subset_closure (Set.mem_range_self i)) x
  · intro x y hx hy
    rw [power4]
    exact law x y ((involution _).mp hx).2 ((involution _).mp hy).2
  · intro H inst s hs top rel
    have q := quotient s hs top rel
    obtain ⟨f,hf,_⟩ := q
    refine ⟨Finite.of_surjective f hf.1, ?_, ?_, quotient s hs top rel⟩
    · rw [← card]
      exact Subgroup.card_dvd_of_surjective f hf.1
    · rw [← card]
      exact Nat.card_le_card_of_surjective f hf.1

#print axioms answer

end UniversalInvolutionGroup.MathlibCheck
