import UniformChart

/-! Binary input for an explicit table. An even address enables a
production. Odd addresses list its children. The distinguished port
is zero. All addresses beyond the end of the word read zero. -/
namespace Morgan.Uniform
open ThreeRows.Bounded ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau

def explicit : System where
  size := fun w => w.size+1
  choices := fun w => w.size+1
  enable := fun w i a => digit w (2*packPair i a) == 1
  uses := fun w i a j => digit w (2*packPair (packPair i a) j+1) == 1
  pos := fun _ => Nat.zero_lt_succ _

theorem pairing {X : Type} {r : X → State} {u v : X → Nat}
    (a : Calc r u) (b : Calc r v) :
    Calc r (fun x => packPair (u x) (v x)) :=
  ((a.add b).mul (a.add b)).add a

theorem explicit_generator : Generator explicit := by
  have n : Calc ctx (fun x => x.1.size+1) :=
    (Calc.read 0 (Calc.k _ 0) (Calc.k _ 0) (Calc.k _ 0)).add (Calc.k _ 1)
  have i : Calc (under ctx) (pos explicit) := (Calc.index _).mod n.up
  have a := pairing i.up (Calc.index _)
  refine ⟨n,n,?_,?_⟩
  · simp only [explicit,beq_iff_eq]
    exact (Calc.read 1 ((Calc.k _ 2).mul a) (Calc.k _ 0) (Calc.k _ 0)).eq (Calc.k _ 1)
  · simp only [explicit,beq_iff_eq]
    have addr := ((Calc.k _ 2).mul (pairing a.up (Calc.index _))).add (Calc.k _ 1)
    exact (Calc.read 1 addr (Calc.k _ 0) (Calc.k _ 0)).eq (Calc.k _ 1)

theorem explicit_decider : Deterministic (language explicit) :=
  one_tape explicit explicit_generator

/-- Direct execution of the chart against a single finite binary input. -/
def recognizes (w : Word) :=
  (run (rules explicit w) (w.size+1)).get ⟨0,explicit.pos w⟩

theorem exact_read (w : Word) : recognizes w = true ↔ language explicit w :=
  exact_chart _ _

example : recognizes #[] = false := by decide
example : recognizes #[true] = true := by decide
-- 0 requires itself, with no other production.
example : recognizes #[true,true] = false := by decide
-- 0 requires 1. Bit 4 enables the leaf at 1.
example : recognizes #[true,false,false,true] = false := by decide
example : recognizes #[true,false,false,true,true] = true := by decide

#print axioms explicit_decider
end Morgan.Uniform
