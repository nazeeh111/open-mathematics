import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.RepresentationTheory.Character

/-! The exact existence question in Kourovka Notebook problem 20.55. -/

set_option autoImplicit false

namespace CharacterTables

open CategoryTheory

/-- Mathlib models irreducible finite-dimensional representations as simple objects. -/
abbrev IrreducibleRepresentation (G : Type) [Group G] :=
  { V : FDRep ℂ G // Simple V }

def irreducibleRepresentationSetoid (G : Type) [Group G] :
    Setoid (IrreducibleRepresentation G) where
  r V W := Nonempty (V.val ≅ W.val)
  iseqv :=
    ⟨fun V => ⟨Iso.refl V.val⟩,
      fun ⟨f⟩ => ⟨f.symm⟩,
      fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- Rows of the ordinary complex character table. -/
def IrreducibleRows (G : Type) [Group G] :=
  Quotient (irreducibleRepresentationSetoid G)

private theorem character_isConj {G : Type} [Group G] (V : FDRep ℂ G)
    {g h : G} (related : IsConj g h) : V.character g = V.character h := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp related
  exact (V.char_conj g a).symm

/-- The entry is the trace of a representative irreducible representation at
a representative element of the conjugacy class. -/
noncomputable def ordinaryEntry {G : Type} [Group G] :
    IrreducibleRows G → ConjClasses G → ℂ :=
  Quotient.lift₂ (fun (V : IrreducibleRepresentation G) g => V.val.character g)
    (by
      intro V g W h hVW hgh
      obtain ⟨f⟩ := hVW
      exact (congrFun (FDRep.char_iso f) g).trans (character_isConj W.val hgh))

/-- Ordinary character tables agree up to independent row and column bijections. -/
def SameOrdinaryTable (G H : Type) [Group G] [Group H] : Prop :=
  ∃ rows : IrreducibleRows G ≃ IrreducibleRows H,
    ∃ cols : ConjClasses G ≃ ConjClasses H,
      ∀ r c, ordinaryEntry r c = ordinaryEntry (rows r) (cols c)

/-- The first trivial derived term is term `n`. -/
def HasDerivedLength (G : Type) [Group G] (n : ℕ) : Prop :=
  derivedSeries G n = ⊥ ∧ ∀ m < n, derivedSeries G m ≠ ⊥

/-- Is there a finite pair of groups with derived lengths exactly 2 and 4
whose ordinary complex character tables agree? -/
def Problem20_55 : Prop :=
  ∃ (G H : Type) (groupG : Group G) (groupH : Group H),
    Finite G ∧ Finite H ∧
      @HasDerivedLength G groupG 2 ∧ @HasDerivedLength H groupH 4 ∧
      @SameOrdinaryTable G H groupG groupH

#print axioms Problem20_55

end CharacterTables
