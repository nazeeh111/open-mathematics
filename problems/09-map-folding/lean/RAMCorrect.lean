import RAMBounded

/-!
# Refinement of the flat chart

The program stores one cell per word and uses the other array for
prefix values. It computes the same answer on the original input bits,
without receiving any advice about corners or the layer order.
-/
namespace Morgan.Chart.RAM
open ThreeRows.Bounded.Bits Program

theorem append_row (q : Flat.Memory) (f : Nat → Flat.Cell) (n : Nat) :
    append q f n = q ++ Array.ofFn (fun i : Fin n => f i.val) := by
  induction n with
  | zero => simp [append]
  | succ n ih => rw [append,Array.ofFn_succ,Array.append_push,ih];rfl

/-- The state of the shift register and the cells emitted up to d. -/
def cursor (w : Word) (d : Nat) : Cursor w :=
  let a := Flat.stream (letters w) (span w) d
  ⟨a.1.pos,Flat.encode (span w) a.1,a.2⟩

theorem cursor_eq (w : Word) (d : Nat) (le : d≤span w) :
    parser.sums id w d = cursor w d := by
  induction d with
  | zero =>
    have e : Flat.encode (span w) ⟨true,0⟩ = offset w := by
      apply Fin.ext
      simp [Flat.encode,offset,Nat.mod_eq_of_lt (show span w < 2*span w+1 by omega)]
    simp only [sums,cursor,Flat.stream,e]
  | succ d ih =>
    let a := (Flat.stream (letters w) (span w) d).1
    have c : a=(totals (letters w) d)[d]! := (Flat.streamed _ _ _).1
    have g := Flat.prefix_bound (letters w) d d
    rw [←c] at g
    let s := (cursor w d).frame d
    have u : Passes.update.eval id s =
        (Flat.encode (span w) (a.advance (letters w d))).val :=
      Passes.sum s a rfl rfl (by change -(span w:Int)<a.sum;omega)
        (by change a.sum<span w;omega)
    have p : Passes.advance.eval id s = (a.advance (letters w d)).pos :=
      Passes.sign s
    have b : parser.update.eval id ((cursor w d).frame d) =
        (Flat.encode (span w) (a.advance (letters w d))).val := u
    have t : parser.sign.eval id ((cursor w d).frame d) = (a.advance (letters w d)).pos := p
    rw [sums,ih (by omega)]
    simp only [b,t,narrow_val]
    rfl

theorem prefix_eq (w : Word) :
    (parser.sums id w (span w)).stored = Flat.codes (letters w) (span w) := by
  rw [cursor_eq w _ (Nat.le_refl _)]
  rfl

theorem entry_eq (w : Word) (v : Array (Flat.Code (span w))) (q : Flat.Memory)
    (j : Nat) (h : j≤span w) :
    Array.ofFn (fun i : Fin (span w+1) =>
      narrow 63 (parser.cell.eval id (frame w v q i.val j))) =
      Flat.row (letters w) (Flat.equalEnds v) (span w) j q := by
  rw [Flat.row]
  congr 1
  funext i
  have e := Rules.cell_eq (frame w v q i.val j) (show j≤span w+1 by omega)
  change narrow 63 (Rules.cell.run (frame w v q i.val j)) = _
  rw [e]
  simp only [frame,Rules.current]
  split
  · exact narrow_val _
  rfl

theorem rows_eq (w : Word) (v : Array (Flat.Code (span w))) (j : Nat) (h : j≤m w) :
    parser.table id w v j =
      Flat.build (letters w) (Flat.equalEnds v) (span w) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have d := (dim w).1
    rw [Program.table,Flat.build,ih (by omega),append_row,entry_eq w v _ j (by omega)]

theorem refines (w : Word) : parser.run id w = Flat.decideMap w := by
  have a : parser.check.eval id (frame w #[] #[] 0 0) = localTest w :=
    Passes.local_eq _
  rw [Program.run,a,Flat.decideMap]
  split
  · simp only [prefix_eq,rows_eq w _ _ (Nat.le_refl _)]
    apply Program.scan_eq
    intro i _
    exact Passes.first_eq (frame w (Flat.codes (letters w) (span w))
      (Flat.memory (letters w) (span w) (m w)) i 0)
  rfl

theorem decision (w : Word) : parser.finite w = true ↔ TwoRows.paperLanguage 2 w := by
  rw [Program.finite_eq,refines,Flat.correct]

#print axioms decision
end Morgan.Chart.RAM
