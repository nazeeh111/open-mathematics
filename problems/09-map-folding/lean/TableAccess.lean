import LengthList

/-! Evaluate layout expressions on binary input, using the access
proof for the length-dependent list. This also works under further
loop indices. -/
namespace ThreeRows.Bounded.Tableau
open Bits Source Columns

variable {X : Type} {d : Data X} {σ : X → State} {v : X → Nat} {P : X → Prop}

structure Installed (d : Data X) (σ : X → State) : Prop where
  load : Access (fun x => (σ x).tape) (fun x => formulaTape (d.src x))
  reg : ∀ x, (σ x).reg = d.reg x

theorem Installed.read (h : Installed d σ) (c : Calc d.state v) : Calc σ v := by
  obtain ⟨e,he⟩ := c
  obtain ⟨u,hu⟩ := h.load.code e
  refine ⟨u,fun x => ?_⟩
  have a := hu x ((σ x).reg)
  rw [h.reg x] at a
  have eq : (⟨(σ x).tape,d.reg x⟩ : State) = σ x := by rw [← h.reg x]
  rw [eq] at a
  exact a.trans (he x)

theorem Installed.test (h : Installed d σ) (a : Test d.state P) :
    Test σ P := h.read a

theorem Installed.up (h : Installed d σ) : Installed d.more (under σ) := by
  refine ⟨access_pull h.load Prod.fst,?_⟩
  intro x
  simp only [under,State.push,Data.more,Data.state,h.reg]

def tables (s : Nat → Input) : Data Word := ⟨fun w => s w.size,fun _ _ => 0⟩

variable {L : Word → Prop} {s : Nat → Input}

theorem Family.set_up (h : Family L s) : Installed (tables s) reader :=
  ⟨h.access,fun _ => rfl⟩

theorem cut_after (d : Bounded.Data X) {u : X → Nat} (h : Calc d.state u) :
    Calc d.state (fun x => before (d.p x) (u x+1)) :=
  (h.add (Calc.k _ 1)).sum (f := fun x => Columns.length (d.p x))
    (d.more.passLength (Calc.index d.state))

end ThreeRows.Bounded.Tableau
