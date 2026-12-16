import BitParsing
import UniformVerifier

/-! Recognize syntax and route ill-formed strings to a fixed
negative map, still with only individual bit queries. -/
namespace ThreeRows.Bounded.Bits

def reader (w : Word) := initial (tape w #[])

theorem check_shape : Test reader Shape := by
  have n : Calc reader (fun w => w.size) := Calc.read 0 (Calc.k _ 0) (Calc.k _ 0) (Calc.k _ 0)
  have d := Calc.index reader
  have l := Calc.index (under reader)
  have good := n.up.up.eq ((d.up.add (Calc.k _ 1)).mul
    (((Calc.k _ 3).mul l).add (Calc.k _ 1)))
  have probe : Calc (under reader) (fun x => digit x.1 x.2) :=
    Calc.read 1 d (Calc.k _ 0) (Calc.k _ 0)
  have stop := probe.eq (Calc.k _ 0)
  have start := d.all (f := fun x j => digit x.1 j = 1) (probe.skip.eq (Calc.k _ 1))
  have hit := (n.up.add (Calc.k _ 1)).any (f := fun x k =>
    x.1.size = (x.2+1)*(3*k+1) ∧ digit x.1 x.2 = 0 ∧
      ∀ j, j < x.2 → digit x.1 j = 1)
    (good.and (stop.and start).up)
  exact n.any (f := fun w m => ∃ k, k < w.size+1 ∧
    w.size = (m+1)*(3*k+1) ∧ digit w m = 0 ∧ ∀ j, j < m → digit w j = 1) hit

theorem lookup_fixed {X : Type} {ρ : X → State} (xs : List Nat)
    {i : X → Nat} (h : Calc ρ i) : Calc ρ (fun x => xs[i x]?.getD 0) := by
  induction xs generalizing i with
  | nil => exact Calc.k _ 0
  | cons y ys ih =>
    refine (h.eq (Calc.k _ 0)).select (Calc.k _ y) (ih (h.sub (Calc.k _ 1))) ?_ ?_
    · intro x hx
      simp [hx]
    · intro x hx
      cases e : i x with
      | zero => contradiction
      | succ k => simp

theorem run_choice (p : Printer) (bad : Array Nat) :
    ∃ q : Printer, ∀ w : Word,
      (Shape w → q.run (tape w #[]) = p.run (tape w #[])) ∧
      (¬ Shape w → q.run (tape w #[]) = bad) := by
  have m : Calc reader (fun w => p.size.val (reader w)) := ⟨p.size,fun _ => rfl⟩
  have z : Calc (under reader) (fun x => p.digit.val (under reader x)) :=
    ⟨p.digit,fun _ => rfl⟩
  classical
  obtain ⟨a,ha⟩ := check_shape.ite m (Calc.k _ bad.size)
  obtain ⟨b,hb⟩ := check_shape.up.ite z (lookup_fixed bad.toList (Calc.index _))
  refine ⟨⟨a,b⟩,fun w => ?_⟩
  have len : a.val (reader w) = if Shape w then p.size.val (reader w) else bad.size := ha w
  have atBit (i : Nat) : b.val ((reader w).push i) =
      if Shape w then p.digit.val ((reader w).push i) else bad.toList[i]?.getD 0 :=
    hb (w,i)
  constructor
  · intro h
    apply Array.ext
    · simp only [Printer.run,Array.size_ofFn]
      exact len.trans (if_pos h)
    · intro i _ _
      simp only [Printer.run,Array.getElem_ofFn]
      exact (atBit i).trans (if_pos h)
  · intro h
    apply Array.ext
    · simp only [Printer.run,Array.size_ofFn]
      exact len.trans (if_neg h)
    · intro i _ hi
      simp only [Printer.run,Array.getElem_ofFn]
      exact (atBit i).trans ((if_neg h).trans (by simp [hi]))

end ThreeRows.Bounded.Bits
