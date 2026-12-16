import PinCorrection
import TableAccess

/-! Produce all label bits uniformly. The program for the unchanged
map depends only on the input length. A bounded search detects the
few joins at which the direction of the stamp path is changed. -/
namespace ThreeRows.Bounded.Tableau
open Bits Source Pins Encoding Columns

variable {L : Word → Prop} {s : Nat → Input}
variable {r c : Word × Nat → Nat}

theorem check_flip :
    Test (under (under reader)) (fun x => flipped x.1.1 x.2) := by
  have i := Calc.index (under reader)
  have a := i.div (Calc.k _ 10)
  have b := i.mod (Calc.k _ 10)
  have j := a.div (Calc.k _ 3)
  have value : Calc (under (under reader)) (fun x => digit x.1.1 (x.2/10/3)) :=
    Calc.read 1 j (Calc.k _ 0) (Calc.k _ 0)
  exact ((a.mod (Calc.k _ 3)).eq (Calc.k _ 0)).and ((j.lt length_calc.up.up).and
    (((b.eq (Calc.k _ 1)).and (value.eq (Calc.k _ 1))).or
      ((b.eq (Calc.k _ 3)).or ((b.eq (Calc.k _ 5)).and (value.eq (Calc.k _ 0))))))

theorem Family.check_change (a : Family L s) (hc : Calc (under reader) c) :
    Test (under reader) (fun x => changeAt (rename (s x.1.size)) x.1 (c x)) := by
  let d := (tables s).more
  have view : Installed d (under reader) := a.set_up.up
  have size := view.read d.passes
  have i := Calc.index (under reader)
  have off := view.up.read (cut_after d.more (Calc.index d.state))
  unfold changeAt
  apply Calc.any size
  exact ((i.add (Calc.k _ 1)).lt size.up).and
    (((hc.up.add (Calc.k _ 1)).eq off).and check_flip)

theorem Family.east (a : Family L s) (hr : Calc (tables s).more.state r)
    (hc : Calc (tables s).more.state c) :
    Test (under reader) (fun x => Physical.eastBit
      (sheet (rename (s x.1.size)) (sites x.1)) (r x) (c x) = true) := by
  let d := (tables s).more
  have view : Installed d (under reader) := a.set_up.up
  have idx := view.read hc
  have upper := (view.read hr).lt (Calc.k _ 3)
  have valid := idx.lt ((view.read d.ncols).sub (Calc.k _ 1))
  apply ((view.test (d.eastBit hr hc)).iff
    (upper.and (valid.and (a.check_change idx))).not).congr
  intro x
  exact (east_change (rename (s x.1.size)) (w := x.1)
    (Nat.mul_le_mul_left _ (a.length x.1.size)) (r x) (c x)).symm

theorem Family.row (a : Family L s) (hr : Calc (tables s).more.state r)
    (hc : Calc (tables s).more.state c) :
    Calc (under reader) (fun x => Physical.digit (Physical.inRow
      (sheet (rename (s x.1.size)) (sites x.1)) (r x) (c x))) := by
  let d := (tables s).more
  have view : Installed d (under reader) := a.set_up.up
  have top := view.test (hr.lt (Calc.k _ 2))
  have u := hc.div (Calc.k _ 2)
  have horizontal := view.test (((hc.mod (Calc.k _ 2)).eq (Calc.k _ 0)).and
    ((u.add (Calc.k _ 1)).lt d.ncols))
  have south : Test (under reader) (fun x => Physical.southBit
      (sheet (rename (s x.1.size)) (sites x.1)) (r x) (c x/2) = true) := by
    apply (view.test (d.southBit hr u)).congr
    intro x
    simp only [Physical.southBit,fixed_seams]
    rfl
  have m : Test (under reader) (fun x => Physical.inRow
      (sheet (rename (s x.1.size)) (sites x.1)) (r x) (c x) = true) := by
    have g := (horizontal.and (a.east hr u)).or (horizontal.not.and south)
    apply top.cases g (a.east hr hc)
    · intro x hx
      dsimp only [d,tables,Data.more,Data.p]
      by_cases e : c x % 2 = 0 ∧ c x/2+1 < columns (program (rename (s x.1.size))) <;>
        simp [Physical.inRow,hx,e]
    · intro x hx
      simp [Physical.inRow,hx]
  exact m.ite (Calc.k _ 0) (Calc.k _ 1)

def wordFor (s : Nat → Input) (w : Word) := bits (rename (s w.size)) (sites w)

theorem Family.printer (a : Family L s) :
    ∃ p : Printer, ∀ w, p.run (query w) = wordFor s w := by
  let d := tables s
  have m := a.set_up.read (((Calc.k _ 5).mul d.ncols).sub (Calc.k _ 3))
  have n := ((Calc.k _ 2).mul d.ncols.up).sub (Calc.k _ 1)
  have i := Calc.index d.state
  have print := a.row (i.div n) (i.mod n)
  obtain ⟨u,hu⟩ := m
  obtain ⟨v,hv⟩ := print
  refine ⟨⟨u,v⟩,fun w => ?_⟩
  have len : u.val (initial (query w)) = 5*ncols (rename (s w.size))-3 := hu w
  apply Array.ext
  · simp only [Printer.run,Array.size_ofFn,wordFor,bits,Physical.bit_count]
    exact len
  · intro j h k
    simp only [Printer.run,wordFor,bits,Physical.serialize,Array.getElem_ofFn]
    exact hv (w,j)

end ThreeRows.Bounded.Tableau
