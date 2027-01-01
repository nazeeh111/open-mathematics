import FrameCode

/-!
# Compiling the conversions to the original single-tape model

The forward converter also accepts a word computed by any bounded
printer. This allows the three-row reduction and the layout change
to be compiled together. The reverse converter works in the presence
of a separate, untouched certificate tape.
-/
namespace MapFormats
open ThreeRows.Bounded ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau
open ThreeRows.Bounded.Tableau.TapeMachine

variable {X : Type} {ρ : X → State} {w z : X → Word}

theorem write_code (h : Nat) (a : Reads ρ w) :
    Reads ρ (fun x => writeFrame h (w x)) := by
  let n := fun x => ((w x).size+h)/(2*h-1)
  have d : Calc ρ n := (a.size.add (Calc.k _ h)).div (Calc.k _ (2*h-1))
  have guard := (Test.const ρ (0<h)).and (((Calc.k _ 0).lt d).and (a.size.eq (count_code h d)))
  have reject : Reads ρ (fun _ => wire 0 []) := by
    refine ⟨Calc.k _ 1,?_⟩
    intro i _
    apply (Calc.k ρ 0).congr
    intro x
    change 0=digit #[false] (i x)
    cases i x with
    | zero => rfl
    | succ j => exact (off_end _ (by simp)).symm
  have answer := branch guard (wrap_code h d a) reject
  have e : (fun x => writeFrame h (w x)) =
      (fun x => if 0<h ∧ 0<n x ∧ (w x).size=count h (n x)
        then wrap h (n x) (w x) else wire 0 []) := by
    funext x
    dsimp only [writeFrame,record,n,wrap]
    split <;> rfl
  rw [e]
  exact answer

theorem read_code (h : Nat) (e : ∀ x, (ρ x).tape=tape (w x) (z x)) :
    Reads ρ (fun x => readFrame h (w x)) := by
  have a := input e
  have b := input (ρ:=under ρ) (w:=fun x => w x.1) (z:=fun x => z x.1)
    (fun x => e x.1)
  have n : Calc ρ (fun x => guess h (w x)) :=
    ((a.size.add (Calc.k _ (3*h))).sub (Calc.k _ 1)).div (Calc.k _ (2+3*(2*h-1)))
  have raw := inspect_code h n a
  have valid := compare a (wrap_code h n raw) b
    (wrap_code h n.up (inspect_code h n.up b))
  exact branch ((Test.const ρ (0<h)).and (((Calc.k _ 0).lt n).and valid))
    raw (empty_word ρ)

theorem write_printable (h : Nat) : Printable (writeFrame h) :=
  print_word (write_code h (input (w:=id) (z:=fun _ => #[]) (fun _ => rfl)))
    (write_code h (input (w:=Prod.fst) (z:=fun _ => #[]) (fun _ => rfl)))

theorem read_printable (h : Nat) : Printable (readFrame h) :=
  print_word (read_code h (w:=id) (z:=fun _ => #[]) (fun _ => rfl))
    (read_code h (w:=Prod.fst) (z:=fun _ => #[]) (fun _ => rfl))

theorem write_after (h : Nat) (p : Printer) :
    Printable (fun w => writeFrame h (emitted p w)) :=
  print_word (write_code h (printed p (w:=id) (fun _ => rfl)))
    (write_code h (printed p (w:=Prod.fst) (fun _ => rfl)))

theorem read_access (h : Nat) :
    Access (fun x : Word × Word => tape x.1 x.2)
      (fun x => tape (readFrame h x.1) x.2) := by
  let ρ := state (fun x : Word × Word => tape x.1 x.2)
  have a := read_code h (ρ:=ρ) (w:=fun x => x.1.1) (z:=fun x => x.1.2)
    (fun _ => rfl)
  intro k i j u hi _ _
  match k with
  | 0 => exact a.size
  | 1 => exact a.bit hi
  | 2 => exact Calc.read 2 hi (Calc.k ρ 0) (Calc.k ρ 0)
  | _+3 => exact Calc.k ρ 0

theorem conversions (h : Nat) : Produces (writeFrame h) ∧ Produces (readFrame h) :=
  ⟨(write_printable h).produces,(read_printable h).produces⟩

#print axioms conversions
end MapFormats
