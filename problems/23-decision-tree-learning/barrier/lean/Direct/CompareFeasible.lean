import Direct.CompareScreen

/-! Subassignments, pruned tree syntax and an involution on each free coordinate. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

abbrev Family (I : Type) := Pattern I → Prop

def downward (D : Family I) := ∀ P Q, Q ⊆ P → D P → D Q

def feasible (D : Family I) (P : Pattern I) : DT I → Prop
  | .leaf _ => True
  | .ask i l r => D P ∧ (∀ b, (i,b) ∉ P) ∧ feasible D (insert (i,false) P) l ∧
      feasible D (insert (i,true) P) r

theorem weaken {D : Family I} (down : downward D) (t : DT I)
    {P Q : Pattern I} (sub : Q ⊆ P) (ok : feasible D P t) : feasible D Q t := by
  induction t generalizing P Q with
  | leaf b => trivial
  | ask i l r hl hr =>
    rw [feasible] at ok ⊢
    exact ⟨down _ _ sub ok.1,fun b u => ok.2.1 b (sub u),
      hl (insert_subset_insert _ sub) ok.2.2.1,hr (insert_subset_insert _ sub) ok.2.2.2⟩

theorem independent {D : Family I} {P : Pattern I} {j : I} {b : Bool}
    (t : DT I) (ok : feasible D P t) (hit : (j,b) ∈ P) {x y : Input I}
    (agree : ∀ i, i ≠ j → x i = y i) : t.run x = t.run y := by
  induction t generalizing P with
  | leaf => rfl
  | ask i l r hl hr =>
    rw [feasible] at ok
    have ne : i ≠ j := by
      rintro rfl
      exact ok.2.1 b hit
    rw [Tree.run,Tree.run,agree i ne,
      hl ok.2.2.1 (mem_insert_of_mem hit),hr ok.2.2.2 (mem_insert_of_mem hit)]

def turn (i : I) : Equiv.Perm (Input I) where
  toFun x := atBit x i (!(x i))
  invFun x := atBit x i (!(x i))
  left_inv x := by
    funext j
    by_cases e : j = i
    · subst j
      simp [atBit]
    simp [atBit,e]
  right_inv x := by
    funext j
    by_cases e : j = i
    · subst j
      simp [atBit]
    simp [atBit,e]

theorem other_bit {i j : I} (ne : j ≠ i) (x : Input I) :
    (turn i) x j = x j := Function.update_of_ne ne _ _

theorem turned (i : I) (x : Input I) : (turn i) x i = !(x i) :=
  Function.update_self _ _ _

theorem subset_case {P : Pattern I} {i : I} (fresh : ∀ b, (i,b) ∉ P)
    (x : Input I) : matchesPins P ((turn i) x) ↔ matchesPins P x := by
  have h (j : I) (b : Bool) (u : (j,b) ∈ P) : j ≠ i := by
    rintro rfl
    exact fresh b u
  exact ⟨fun m j b u => (other_bit (h _ _ u) x).symm.trans (m _ _ u),
    fun m j b u => (other_bit (h _ _ u) x).trans (m _ _ u)⟩

theorem branch_case (P : Pattern I) (i : I) (b : Bool) (x : Input I) :
    matchesPins (insert (i,b) P) x ↔ x i = b ∧ matchesPins P x := by
  constructor
  · intro h
    exact ⟨h _ _ (mem_insert_self _ _),fun j c a => h _ _ (mem_insert_of_mem a)⟩
  rintro ⟨e,h⟩ j c v
  rcases mem_insert.mp v with eq|mem
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact e
  exact h _ _ mem

end Direct.Compare
