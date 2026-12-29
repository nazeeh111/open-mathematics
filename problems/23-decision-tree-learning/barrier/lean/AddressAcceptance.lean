import Direct.AddressPromise

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace CheckAddress

variable {I : Type} {f : Finset I → Prop} {P C U X : Finset I}

theorem repair (m : Monotone f) (same : Comparable f C)
    (p : Prime f P) {i : I} (a : i ∈ P \ C) (x : Repair f P i X) :
    (X ⊆ C ∧ P \ C ⊆ repaired f P X) ∨
    (Disjoint X C ∧ repaired f P X ⊆ P \ C) :=
  classify m ((flat_iff m).mpr same) p a x

theorem choose (f : Finset I → Prop) (free : Finset I) :
    (options f free).card ≤ 2 :=
  options_size f free

theorem covers (m : Monotone f) (same : Comparable f C)
    (scope : C ⊆ U) (lo : ∀ Y, Disjoint Y C → ¬ f Y) (hi : f C) :
    ∃ j ∈ options f U, j ∈ C :=
  options_hit m ((flat_iff m).mpr same) hi lo scope

theorem off_promise (m : Monotone f) (k w : ℕ) (t : Tree I)
    (used : ∀ Y, f Y ↔ f (Y ∩ U)) (reported : learn w k f U = some t) :
    ∀ Y, t.eval Y ↔ f Y :=
  (Direct.Address.sound m used reported).exact_on

theorem tally (k w : ℕ) (f : Finset I → Prop) (U : Finset I) :
    volume w k f U + 2^(k+w) ≤ 2 * (4^k * 2^w) :=
  work f U

theorem target [Fintype I] (k w : ℕ) (m : Monotone f)
    (address : ∃ B : Finset I, B.card ≤ k ∧
      (∀ A D, A ⊆ D → D ⊆ B → Live f B A → Live f B D →
        ∀ z, Disjoint z B → (f (A ∪ z) ↔ f (D ∪ z))) ∧
      ∀ A ⊆ B, (univ.filter fun j => j ∉ B ∧
        ∃ y, Disjoint y B ∧ j ∉ y ∧ ¬ f (A ∪ y) ∧ f (A ∪ insert j y)).card ≤ w) :
    ∃ t, learn w k f univ = some t ∧ (∀ x, t.eval x ↔ f x) ∧
      t.fresh univ ∧ t.depth ≤ k+w ∧ t.leaves ≤ 2^(k+w) := by
    have hyp : ∃ C : Finset I, C.card ≤ k ∧ Comparable f C ∧
        ∀ A ⊆ C, (active f C A).card ≤ w := by
      obtain ⟨B,sz,co,cap⟩ := address
      refine ⟨B,sz,co,fun A sub => ?_⟩
      have eq : active f B A = (univ.filter fun j => j ∉ B ∧
          ∃ y, Disjoint y B ∧ j ∉ y ∧ ¬ f (A ∪ y) ∧ f (A ∪ insert j y)) := by
        ext
        simp [active, Essential]
      rw [eq]
      exact cap A sub
    exact Direct.Address.hidden k w f m hyp

end CheckAddress

#print axioms CheckAddress.repair
#print axioms CheckAddress.choose
#print axioms CheckAddress.covers
#print axioms CheckAddress.off_promise
#print axioms CheckAddress.tally
#print axioms CheckAddress.target
