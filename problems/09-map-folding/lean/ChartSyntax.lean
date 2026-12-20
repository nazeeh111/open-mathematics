import UniformChart

/-! A fixed expression syntax for random access to a finite chart.
The three indices denote the current port, rule number and proposed child. -/
namespace Morgan.Indexed
open ThreeRows.Bounded ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau Uniform

inductive E where
  | len | port | alt | child
  | lit (n : Nat)
  | bit (i : E)
  | op (o : Op) (a b : E)
  | branch (t a b : E)

namespace E

instance {n : Nat} : OfNat E n := ⟨.lit n⟩
instance : Add E := ⟨.op .add⟩
instance : Sub E := ⟨.op .sub⟩
instance : Mul E := ⟨.op .mul⟩
instance : Div E := ⟨.op .div⟩
instance : Mod E := ⟨.op .mod⟩

def eq := op .eq
def lt := op .lt

def eval (w : Word) (p a j : Nat) : E → Nat
  | .len => w.size
  | .port => p
  | .alt => a
  | .child => j
  | .lit n => n
  | .bit i => digit w (eval w p a j i)
  | .op o x y => o.act (eval w p a j x) (eval w p a j y)
  | .branch t x y => if eval w p a j t = 0 then eval w p a j y else eval w p a j x

theorem expressible {X : Type} {ρ : X → State} (w z : X → Word)
    (ht : ∀ x, (ρ x).tape = tape (w x) (z x))
    {p a j : X → Nat} (hp : Calc ρ p) (ha : Calc ρ a) (hj : Calc ρ j) (e : E) :
    Calc ρ (fun x => eval (w x) (p x) (a x) (j x) e) := by
  induction e with
  | len =>
    apply (Calc.read 0 (Calc.k ρ 0) (Calc.k ρ 0) (Calc.k ρ 0)).congr
    intro x; rw [ht]; rfl
  | port => exact hp
  | alt => exact ha
  | child => exact hj
  | lit n => exact Calc.k _ n
  | bit i ih =>
    apply (Calc.read 1 ih (Calc.k _ 0) (Calc.k _ 0)).congr
    intro x; rw [ht]; rfl
  | op o x y hx hy => exact Calc.op o hx hy
  | branch t x y h u v =>
    obtain ⟨c,hc⟩ := h
    obtain ⟨d,hd⟩ := u
    obtain ⟨f,hf⟩ := v
    exact ⟨.branch c d f,fun i => by simp only [Code.val,hc,hd,hf,eval]⟩

end E

structure Spec where
  lastPort : E
  count : E
  check : E
  includes : E

def system (s : Spec) : System where
  size w := s.lastPort.eval w 0 0 0 + 1
  choices w := s.count.eval w 0 0 0
  enable w i a := s.check.eval w i a 0 == 1
  uses w i a j := s.includes.eval w i a j == 1
  pos _ := Nat.zero_lt_succ _

theorem generates (s : Spec) : Generator (system s) := by
  have base (e : E) : Calc ctx (fun x => e.eval x.1 0 0 0) :=
    E.expressible Prod.fst Prod.snd (fun _ => rfl) (Calc.k _ 0) (Calc.k _ 0) (Calc.k _ 0) e
  have size := (base s.lastPort).add (Calc.k _ 1)
  have i : Calc (under ctx) (pos (system s)) := (Calc.index _).mod size.up
  have a := Calc.index (under ctx)
  refine ⟨size,base _,?_,?_⟩
  · simp only [system, beq_iff_eq]
    exact (E.expressible (fun x => x.1.1.1) (fun x => x.1.1.2) (fun _ => rfl)
      i.up a (Calc.k _ 0) s.check).eq (Calc.k _ 1)
  · simp only [system, beq_iff_eq]
    exact (E.expressible (fun x => x.1.1.1.1) (fun x => x.1.1.1.2) (fun _ => rfl)
      i.up.up a.up (Calc.index _) s.includes).eq (Calc.k _ 1)

theorem decidable_in_P (s : Spec) : Deterministic (language (system s)) :=
  one_tape _ (generates s)

#print axioms decidable_in_P
end Morgan.Indexed
