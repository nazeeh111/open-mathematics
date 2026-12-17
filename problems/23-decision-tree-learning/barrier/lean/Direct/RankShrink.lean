import Direct.RankUniform
import Mathlib.Data.Nat.Log

/-! An arbitrary light block restricts candidates through the span of
its list. Keep enough of these restrictions to force dimension at most
four times the maximum list length. -/

open Finset Direct.Coding
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity
variable {m n N J h g d T : ℕ}

def preimage (A : Hom d n) (L : Finset (Word n)) :=
  Submodule.comap A (Submodule.span Bit (L : Set (Word n)))

theorem contraction (A : Hom d n) (L : Finset (Word n))
    (large : d ≤ 2*Module.finrank Bit (LinearMap.range A)) (few : L.card ≤ T)
    (threshold : 4*T < d) :
    4*Module.finrank Bit (preimage A L) ≤ 3*d := by
  let W := preimage A L
  let f := A.domRestrict W
  have sub : LinearMap.range f ≤ Submodule.span Bit (L : Set (Word n)) := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have image : Module.finrank Bit (LinearMap.range f) ≤ T :=
    (Submodule.finrank_mono sub).trans ((finrank_span_finset_le_card L).trans few)
  have well : ∀ x ∈ LinearMap.ker f, W.subtype x ∈ LinearMap.ker A := fun _ a => a
  let i := W.subtype.restrict well
  have inj : Function.Injective i := by
    intro x y e
    have eq := congrArg (fun z : LinearMap.ker A => z.val) e
    exact Subtype.ext (Subtype.ext eq)
  have kernel : Module.finrank Bit (LinearMap.ker f) ≤ Module.finrank Bit (LinearMap.ker A) :=
    LinearMap.finrank_le_finrank_of_injective inj
  have split := A.finrank_range_add_finrank_ker
  rw [show Module.finrank Bit (Word d) = d by simp [Word,Module.finrank_pi]] at split
  have total := f.finrank_range_add_finrank_ker
  change 4 * Module.finrank Bit W ≤ 3*d
  omega

theorem parameterize (V : Hom d m) (inj : Function.Injective V)
    (W : Submodule Bit (Word d)) :
    ∃ U : Hom (Module.finrank Bit W) m, Function.Injective U ∧
      ∀ x ∈ W, V x ∈ LinearMap.range U := by
  let e := (Module.finBasis Bit W).equivFun.symm
  let p := W.subtype.comp e.toLinearMap
  refine ⟨V.comp p,inj.comp (Subtype.val_injective.comp e.injective),?_⟩
  intro x hx
  obtain ⟨z,eq⟩ := e.surjective (⟨x,hx⟩ : W)
  exact ⟨z,congrArg V (congrArg Subtype.val eq)⟩

abbrev Lists (h g : ℕ) := Fin (2*g) → Finset (Word (8*h))
def admits (E : Hom m N) (z : Family N J h g) (L : Lists h g)
    (i : Fin (2*g)) (x : Word m) := measure (z i) (E x) ∈ L i

theorem pick {E : Hom m N} {z : Family N J h g} (good : ¬failure E z)
    {B : Finset (Fin (2*g))} (few : B.card ≤ g) (V : Hom d m)
    (inj : Function.Injective V) (pos : 0 < d) (cap : d ≤ J) :
    ∃ i ∉ B, ¬low (E.comp V) (z i) := by
  by_contra! none
  have sub : Bᶜ ⊆ univ.filter fun i => low (E.comp V) (z i) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,none i (mem_compl.mp hi)⟩
  have h := card_compl_add_card B
  rw [Fintype.card_fin] at h
  exact good ⟨d,pos,cap,V,inj,le_trans (by omega : g ≤ Bᶜ.card) (card_le_card sub)⟩

theorem shrink {E : Hom m N} {z : Family N J h g} (good : ¬failure E z)
    {B : Finset (Fin (2*g))} (few : B.card ≤ g) (L : Lists h g)
    (limit : ∀ i ∉ B, (L i).card ≤ T)
    (V : Hom d m) (inj : Function.Injective V) (high : 4*T < d) (cap : d ≤ J) :
    ∃ (i : Fin (2*g)) (e : ℕ) (U : Hom e m), i ∉ B ∧ 4*e ≤ 3*d ∧
      Function.Injective U ∧ ∀ x ∈ LinearMap.range V,
        admits E z L i x → x ∈ LinearMap.range U := by
  obtain ⟨i,out,ok⟩ := pick good few V inj (by omega) cap
  let A := (measure (z i)).comp (E.comp V)
  let W := preimage A (L i)
  have small := contraction A (L i) (le_of_not_gt ok) (limit i out) high
  obtain ⟨U,inject,live⟩ := parameterize V inj W
  refine ⟨i,_,U,out,small,inject,?_⟩
  rintro _ ⟨x,rfl⟩ hit
  exact live x (Submodule.subset_span (R := Bit) (s := (L i : Set (Word (8*h)))) hit)

end Direct.Parity
