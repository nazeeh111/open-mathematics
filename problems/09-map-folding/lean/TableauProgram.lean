import TableauSteps
import CompileClauses

/-! A reduction on actual words for every polynomially clocked
one-tape machine. The machine and its clock are fixed before
the printer and its polynomial bound, all before the input. -/
namespace ThreeRows.Bounded.Tableau
open Bits

theorem poly_calc {X : Type} {ρ : X → State} {f : X → Nat}
    (p : Poly) (h : Calc ρ f) : Calc ρ (fun x => p.atN (f x)) := by
  induction p with
  | const n => exact Calc.k _ n
  | id => exact h
  | add _ _ l r => exact l.add r
  | mul _ _ l r => exact l.mul r

theorem length_calc : Calc reader (fun w => w.size) :=
  Calc.read 0 (Calc.k _ 0) (Calc.k _ 0) (Calc.k _ 0)

theorem initial_calc (m : Machine) :
    Calc (under reader) (fun x => (m.initial x.1[x.2]?).val) := by
  have bit : Calc (under reader) (fun x => digit x.1 x.2) :=
    Calc.read 1 (Calc.index reader) (Calc.k _ 0) (Calc.k _ 0)
  apply ((Calc.index reader).lt length_calc.up).select
    ((bit.eq (Calc.k _ 1)).ite (Calc.k _ (m.initial (some true)).val)
      (Calc.k _ (m.initial (some false)).val)) (Calc.k _ (m.initial none).val)
  · intro x h
    rw [Array.getElem?_eq_getElem h,in_range h]
    cases x.1[x.2] <;> rfl
  · intro x h
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem print_all (m : Machine) (p : Poly) :
    Represents reader (fun w => Constraints m w (p.atN w.size)) := by
  have clk := poly_calc p length_calc
  have width : Calc reader (fun w => span w (p.atN w.size)) :=
    (length_calc.add clk).add (Calc.k _ 1)
  unfold Constraints
  refine Represents.and (unit_clause (Calc.k _ (Key.head 0 0 m.start.val).id) true)
    (Represents.and ?_ (Represents.and ?_ ?_))
  · apply Represents.forall_lt width
    exact unit_clause (cell_id (Calc.k _ 0) (Calc.index _) (initial_calc m)) true
  · apply Represents.forall_lt clk
    apply Represents.forall_lt width.up
    apply Represents.fin
    intro q
    apply Represents.fin
    intro a
    exact step_clauses m q a width.up.up (Calc.index reader).up (Calc.index _)
  · apply Represents.forall_lt width
    apply Represents.fin
    intro q
    exact Represents.cond (Test.const _ (m.final q = false))
      (unit_clause (head_id clk.up (Calc.index _) q.val) false)

theorem hard (m : Machine) (p : Poly) : Reduces (m.language p) :=
  (print_all m p).reduce (fun w => corresponds m w p)

def Nondeterministic (L : Word → Prop) :=
  ∃ (m : Machine) (p : Poly), ∀ w, L w ↔ m.language p w

theorem all_machines {L : Word → Prop} (h : Nondeterministic L) : Reduces L := by
  obtain ⟨m,p,e⟩ := h
  exact (print_all m p).reduce (fun w => (e w).trans (corresponds m w p))

/-- Simultaneous hardness and membership certificates. The first
uses clocked machines and a deterministic output program. The second
uses a bounded binary witness and a deterministic checking program. -/
theorem classification :
    (∀ L, Nondeterministic L → Reduces L) ∧
    ∃ (c : Code) (q : Poly), ∀ w : Word,
      (∀ z : Word, c.cost (initial (tape w z)) ≤ q.atN (w.size+1)) ∧
      (foldable w ↔ ∃ z : Word, z.size ≤ (2*w.size)^2 ∧
        c.val (initial (tape w z)) = 1) := by
  obtain ⟨c,q,h⟩ := verifier
  exact ⟨fun _ => all_machines,c,q,fun w => ⟨fun z => ((h w).1 z).1,(h w).2⟩⟩

end ThreeRows.Bounded.Tableau
