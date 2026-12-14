import BoundedDirection
import InputReduction

/-! One printer, of fixed syntax independent of the formula, produces
the actual array of mountain and valley labels. -/
namespace ThreeRows.Bounded
open Source Encoding Transmission Columns Lift Physical

def localMountain (f : Program) (r c r' c' p : Nat) :=
  ((r+c)%2 == 0) == direction f (localCell f r c) (localCell f r' c') p

variable {X : Type} (d : Data X) {r c r' c' p : X → Nat}

theorem Data.label (hr : Calc d.state r) (hc : Calc d.state c)
    (hr' : Calc d.state r') (hc' : Calc d.state c') (hp : Calc d.state p) :
    Test d.state (fun x => localMountain (d.p x) (r x) (c x) (r' x) (c' x) (p x) = true) := by
  have a := d.arrow (d.localAddress hr hc) (d.localAddress hr' hc') hp
  apply ((((hr.add hc).mod (Calc.k _ 2)).eq (Calc.k _ 0)).iff a).congr
  intro x
  have eq (i : Nat) (b : Bool) : (i = 0 ↔ b = true) ↔ ((i == 0) == b) = true := by
    cases b <;> simp
  exact eq _ _

theorem Data.eastBit (hr : Calc d.state r) (hc : Calc d.state c) :
    Test d.state (fun x => Physical.eastBit (assignment (d.p x)) (r x) (c x) = true) := by
  have bound := (hr.lt (Calc.k _ 3)).and (hc.lt (d.ncols.sub (Calc.k _ 1)))
  have lab := d.label hr hc hr (hc.add (Calc.k _ 1)) (hc.mod (Calc.k _ 2))
  apply bound.cases lab (Test.const _ False)
  · intro x h
    simp only [Physical.eastBit,dif_pos h,assignment,mountain,natural,even,arrowBit,
      atFace,east_page,localMountain]
  · intro x h
    simp [Physical.eastBit,h]

theorem Data.southBit (hr : Calc d.state r) (hc : Calc d.state c) :
    Test d.state (fun x => Physical.southBit (assignment (d.p x)) (r x) (c x) = true) := by
  have bound := (hr.lt (Calc.k _ 2)).and (hc.lt d.ncols)
  have lab := d.label hr hc (hr.add (Calc.k _ 1)) hc ((Calc.k _ 2).add hr)
  apply bound.cases lab (Test.const _ False)
  · intro x h
    simp only [Physical.southBit,dif_pos h,assignment,mountain,natural,even,arrowBit,
      atFace,Fin.val_succ,south_page h.1,localMountain]
    rfl
  · intro x h
    simp [Physical.southBit,h]

theorem Data.rowDigit (hr : Calc d.state r) (hc : Calc d.state c) :
    Calc d.state (fun x => digit (inRow (assignment (d.p x)) (r x) (c x))) := by
  have top := hr.lt (Calc.k _ 2)
  have u := hc.div (Calc.k _ 2)
  have horizontal := ((hc.mod (Calc.k _ 2)).eq (Calc.k _ 0)).and
    ((u.add (Calc.k _ 1)).lt d.ncols)
  have b : Test d.state (fun x => inRow (assignment (d.p x)) (r x) (c x) = true) := by
    have a := (horizontal.and (d.eastBit hr u)).or (horizontal.not.and (d.southBit hr u))
    apply top.cases a (d.eastBit hr hc)
    · intro x h
      by_cases e : c x % 2 = 0 ∧ c x/2+1 < columns (d.p x) <;> simp [inRow,h,e]
    · intro x h; simp [inRow,h]
  exact b.ite (Calc.k _ 0) (Calc.k _ 1)

/-- This is a statement about fixed code, not a different circuit
chosen separately for each input size. -/
theorem uniform_printer :
    ∃ p : Printer, ∀ s : Input, p.run (formulaTape s) = compile s := by
  let d : Data Input := ⟨id,fun _ _ => 0⟩
  have m := ((Calc.k _ 5).mul d.ncols).sub (Calc.k _ 3)
  have w := ((Calc.k _ 2).mul d.ncols.up).sub (Calc.k _ 1)
  have j := Calc.index d.state
  have digitCode := d.more.rowDigit (j.div w) (j.mod w)
  obtain ⟨u,hu⟩ := m
  obtain ⟨v,hv⟩ := digitCode
  refine ⟨⟨u,v⟩,fun s => ?_⟩
  have len : u.val (initial (formulaTape s)) = 5*columns (program (rename s))-3 := hu s
  have word (i : Nat) :
      v.val ((initial (formulaTape s)).push i) =
        digit (inRow (assignment (program (rename s)))
          (i/(2*columns (program (rename s))-1)) (i%(2*columns (program (rename s))-1))) :=
    hv (s,i)
  apply Array.ext
  · simp only [Printer.run,Array.size_ofFn,compile,explicit_size]
    exact len
  · intro i h k
    simp only [Printer.run,compile,output,serialize,Array.getElem_ofFn]
    exact word i

/-- The single uniform reduction, the syntactic polynomial time
bound for its printer and the quadratic bound on its output. -/
theorem polynomial_reduction :
    ∃ (p : Printer) (q : Poly), ∀ s : Input,
      p.cost (formulaTape s) ≤ q.atN (s.length+1) ∧
      p.run (formulaTape s) = compile s ∧
      (p.run (formulaTape s)).size ≤ 6300 * (4*s.length+1)^2 ∧
      (∀ b ∈ p.run (formulaTape s), b = 0 ∨ b = 1) ∧
      (satisfiable s ↔ accepts (p.run (formulaTape s))) := by
  obtain ⟨p,h⟩ := uniform_printer
  refine ⟨p,p.bound,fun s => ⟨p.polynomial (formula_bound s),h s,?_⟩⟩
  rw [h s]
  exact ⟨(quadratic s).1,(quadratic s).2,compile_iff s⟩

end ThreeRows.Bounded
