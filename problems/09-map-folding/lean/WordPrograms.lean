import GroupedInput

/-!
# Building one-tape transducers for changes of representation

The three-row proof has a compiler for bounded natural-number
expressions. For a word-valued computation it suffices to give
expressions for its length and for one digit at a variable position.
All positions beyond the word return zero. We will also use this
interface for the output of a reduction, before the word is printed.
-/
namespace MapFormats
open ThreeRows.Bounded ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau
open ThreeRows.Bounded.Tableau.TapeMachine

variable {X : Type} {ρ σ : X → State} {w z : X → Word} {i : X → Nat}

structure Reads (ρ : X → State) (w : X → Word) : Prop where
  size : Calc ρ (fun x => (w x).size)
  bit : ∀ {i : X → Nat}, Calc ρ i → Calc ρ (fun x => digit (w x) (i x))

theorem input (e : ∀ x, (ρ x).tape=tape (w x) (z x)) : Reads ρ w := by
  constructor
  · exact (Calc.read 0 (Calc.k ρ 0) (Calc.k _ 0) (Calc.k _ 0)).congr
      (fun x => by rw [e x];rfl)
  intro i hi
  exact (Calc.read 1 hi (Calc.k _ 0) (Calc.k _ 0)).congr
    (fun x => by rw [e x];rfl)

theorem empty_word (ρ : X → State) : Reads ρ (fun _ => #[]) := by
  refine ⟨Calc.k _ 0,fun {i} _ => ?_⟩
  exact (Calc.k _ 0).congr (fun x => by simp [digit])

theorem branch {p : X → Prop} [DecidablePred p] (c : Test ρ p)
    (a : Reads ρ w) (b : Reads ρ z) :
    Reads ρ (fun x => if p x then w x else z x) := by
  constructor
  · exact (c.ite a.size b.size).congr (fun x => by split <;> rfl)
  exact fun {_} h => (c.ite (a.bit h) (b.bit h)).congr (fun x => by split <;> rfl)

theorem off_end (a : Word) {j : Nat} (l : ¬ j<a.size) : digit a j=0 := by
  rw [digit,Array.getElem?_eq_none (Nat.le_of_not_lt l)]
  rfl

theorem equal_words (a b : Word) :
    a=b ↔ a.size=b.size ∧ ∀ j, j<a.size → digit a j=digit b j := by
  refine ⟨fun e => by subst b;simp,?_⟩
  rintro ⟨size,h⟩
  apply Array.ext size
  intro j u v
  have d := h j u
  rw [in_range u,in_range v] at d
  cases e : a[j] <;> cases f : b[j] <;> simp [e,f] at d ⊢

theorem compare (a : Reads ρ w) (b : Reads ρ z)
    (u : Reads (under ρ) (fun x => w x.1)) (v : Reads (under ρ) (fun x => z x.1)) :
    Test ρ (fun x => w x=z x) :=
  ((a.size.eq b.size).and (a.size.all (f:=fun x j => digit (w x) j=digit (z x) j)
    ((u.bit (Calc.index ρ)).eq (v.bit (Calc.index ρ))))).congr
    (fun x => (equal_words (w x) (z x)).symm)

def Printable (f : Word → Word) := ∃ p : Printer, ∀ w, emitted p w=f w

theorem print_word {f : Word → Word} (a : Reads reader f)
    (b : Reads (under reader) (fun x => f x.1)) : Printable f := by
  obtain ⟨u,hu⟩ := a.size
  obtain ⟨v,hv⟩ := b.bit (Calc.index reader)
  refine ⟨⟨u,v⟩,fun x => ?_⟩
  apply Array.ext
  · simp only [emitted,mapWord,Array.size_map,Printer.run,Array.size_ofFn]
    exact hu x
  intro j _ k
  have d : v.val ((reader x).push j)=digit (f x) j := hv (x,j)
  simp only [emitted,mapWord,Array.getElem_map,Printer.run,Array.getElem_ofFn]
  change (v.val ((reader x).push j) == 1) = _
  rw [d,in_range k]
  cases (f x)[j] <;> rfl

/-- Substitute bounded expressions for registers without changing any
    input queries. The sum case binds one fresh register. -/
private theorem rebind (e : Code) (same : ∀ x, (ρ x).tape=(σ x).tape)
    (reg : ∀ j, Calc ρ (fun x => (σ x).reg j)) :
    Calc ρ (fun x => e.val (σ x)) := by
  induction e generalizing X with
  | lit k => exact Calc.k _ k
  | reg j => exact reg j
  | read f a b c ha hb hc =>
    exact (Calc.read f (ha same reg) (hb same reg) (hc same reg)).congr
      (fun x => by rw [same];rfl)
  | op f a b ha hb => exact Calc.op f (ha same reg) (hb same reg)
  | branch a b c ha hb hc =>
    exact ((ha same reg).eq (Calc.k _ 0)).ite (hc same reg) (hb same reg)
  | sum a b ha hb =>
    refine (ha same reg).sum (f:=fun x j => b.val ((σ x).push j)) ?_
    apply hb (ρ:=under ρ) (σ:=under σ) (fun x => same x.1)
    rintro (_|j)
    · exact Calc.index ρ
    exact (reg j).up

theorem printed (p : Printer) (same : ∀ x, (ρ x).tape=(reader (w x)).tape) :
    Reads ρ (fun x => emitted p (w x)) := by
  have sz : Calc ρ (fun x => (emitted p (w x)).size) := by
    simp only [emitted,mapWord,Array.size_map,Printer.run,Array.size_ofFn]
    exact rebind p.size (σ:=fun x => reader (w x)) same (fun _ => Calc.k _ 0)
  refine ⟨sz,?_⟩
  intro i hi
  have d := rebind p.digit (ρ:=ρ) (σ:=fun x => (reader (w x)).push (i x)) same
    (by rintro (_|j);exact hi;exact Calc.k _ 0)
  refine (hi.lt sz).select ((d.eq (Calc.k _ 1)).ite (Calc.k _ 1) (Calc.k _ 0))
    (Calc.k _ 0) ?_ (fun x => off_end _)
  intro x l
  rw [in_range l]
  simp only [emitted,mapWord,Array.getElem_map,Printer.run,Array.getElem_ofFn]
  change (p.digit.val ((reader (w x)).push (i x)) == 1).toNat = _
  simp [Bool.toNat]

theorem Printable.produces {f : Word → Word} (h : Printable f) : Produces f := by
  obtain ⟨p,hp⟩ := h
  rw [← funext hp]
  exact produce p

end MapFormats
