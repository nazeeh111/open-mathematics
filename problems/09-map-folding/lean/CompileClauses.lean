import ClausePrograms
import BitComplexity

/-! A uniform list of triples gives a uniform printer for the
physical labelled grid, by substitution into the reduction. -/
namespace ThreeRows.Bounded.Tableau
open Source Bits

def Table.triples (t : Table) : Input :=
  List.ofFn fun j : Fin t.size =>
    Vector.ofFn fun a : Fin 3 => t.entry j.val a.val

theorem Table.length (t : Table) : t.triples.length = t.size := by simp [triples]

theorem Table.lit (t : Table) (j : Fin t.triples.length) (a : Fin 3) :
    literal t.triples j a = t.entry j.val a.val := by
  simp [literal,triples,Vector.get]

theorem Table.sat (t : Table) : satisfiable t.triples ↔ ∃ v, t.holds v := by
  apply exists_congr
  intro v
  constructor
  · intro h j hj
    have len := t.length
    obtain ⟨i,hi⟩ := h ⟨j,by omega⟩
    rw [lit] at hi
    exact ⟨i.val,i.isLt,hi⟩
  · intro h j
    obtain ⟨k,hk,ok⟩ := h j.val (by rw [← t.length]; exact j.isLt)
    exact ⟨⟨k,hk⟩,by rw [lit]; exact ok⟩

theorem Table.raw (t : Table) (j i : Nat) :
    Bounded.raw t.triples j i = if j < t.size ∧ i < 3 then t.entry j i else (0,false) := by
  unfold Bounded.raw
  split
  · rename_i h
    rw [Table.lit,if_pos (by simpa only [Table.length] using h)]
  · rename_i h
    rw [if_neg (by simpa only [Table.length] using h)]

theorem name_test (s : Input) (j a k : Nat) :
    (k < 3*s.length ∧ (Bounded.raw s (k/3) (k%3)).1 = (Bounded.raw s j a).1) ↔
      (names s)[k]? = some (Bounded.raw s j a).1 := by
  by_cases hk : k < 3*s.length
  · have eq := name_at s (k/3) (k%3) (by omega) (by omega)
    rw [Nat.div_add_mod] at eq
    simp [hk,eq]
  · rw [List.getElem?_eq_none (by rw [Source.size]; omega)]
    simp [hk]

variable {t : Word → Table}

def query (x : Word) := tape x #[]

theorem input_view : View reader (state query) Prod.fst :=
  ⟨fun _ => rfl,fun _ => Calc.k _ 0⟩

theorem Printable.raw (p : Printable reader t)
    {i j : Word × (Nat → Nat) → Nat}
    (hi : Calc (state query) i) (hj : Calc (state query) j) :
    DrawLit (state query)
      (fun x => Bounded.raw (t x.1).triples (i x) (j x)) := by
  simp only [Table.raw]
  exact DrawLit.select ((hi.lt (input_view.calc p.size)).and (hj.lt (Calc.k _ 3)))
    (p.entry input_view hi hj) (DrawLit.sign (Calc.k _ 0) false)

theorem Printable.access (p : Printable reader t) :
    Access query (fun x => formulaTape (t x).triples) := by
  intro k i j u hi hj hu
  have len : Calc (state query) (fun x => (t x.1).triples.length) :=
    (input_view.calc p.size).congr (fun x => (t x.1).length.symm)
  match k with
  | 0 => exact len
  | 1 => exact (p.raw hi hj).2
  | 2 =>
    have left := (p.raw (hu.div (Calc.k _ 3)) (hu.mod (Calc.k _ 3))).1
    have right := (p.raw hi hj).1
    have ok := ((hu.lt ((Calc.k _ 3).mul len)).and (left.eq right)).congr
      (fun x => name_test (t x.1).triples (i x) (j x) (u x))
    exact choose _ ok
  | _+3 => exact Calc.k _ 0

def Reduces (L : Word → Prop) :=
  ∃ (p : Printer) (q : Poly), ∀ w : Word,
    let v := p.run (tape w #[])
    p.cost (tape w #[]) ≤ q.atN (w.size+1) ∧
    grid v ∧ labels (mapWord v) = v ∧ (L w ↔ foldable (mapWord v))

theorem Represents.reduce {P : Word → Valuation → Prop} {L : Word → Prop}
    (h : Represents reader P) (e : ∀ w, L w ↔ ∃ v, P w v) : Reduces L := by
  obtain ⟨t,ht,ok⟩ := h
  obtain ⟨p,hp⟩ := uniform_printer
  obtain ⟨r,hr⟩ := ht.access.printer p
  refine ⟨r,r.bound,fun w => ⟨r.polynomial (small w #[]),?_⟩⟩
  have eq : r.run (tape w #[]) = Source.compile (t w).triples :=
    (hr w).trans (hp (t w).triples)
  have g := well_formed (t w).triples
  have f := as_labels (grid_binary g)
  rw [eq]
  refine ⟨g,f,?_⟩
  unfold foldable
  rw [f,← compile_iff,Table.sat,e]
  exact exists_congr (fun v => (ok w v).symm)

end ThreeRows.Bounded.Tableau
