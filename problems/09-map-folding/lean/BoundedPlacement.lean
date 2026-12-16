import BoundedIncidence
import Addresses

/-! Uniform expressions for all pass and slot addresses. -/
namespace ThreeRows.Bounded
open Source Encoding Transmission Columns Lift

variable {X : Type} {ρ : X → State} {u : X → Nat}

theorem Calc.menu (h : Calc ρ u) {n : Nat} (small : ∀ x, u x < n) :
    Choice ρ u := by
  intro F H
  have aux (i : Nat) : ∃ g, Calc ρ g ∧ ∀ x, u x < i → g x = F (u x) x := by
    induction i with
    | zero => exact ⟨F 0,H 0,fun _ z => False.elim (Nat.not_lt_zero _ z)⟩
    | succ i ih =>
      obtain ⟨g,a,b⟩ := ih
      refine ⟨_,(h.eq (Calc.k _ i)).ite (H i) a,?_⟩
      intro x hx
      by_cases e : u x = i
      · simp [e]
      · simp [e,b x (by omega)]
  obtain ⟨g,a,b⟩ := aux n
  exact a.congr (fun x => b x (small x))

theorem Choice.test {A : Type} {v : X → A} (h : Choice ρ v)
    (F : A → X → Prop) (H : ∀ a, Test ρ (F a)) :
    Test ρ (fun x => F (v x) x) :=
  h (fun a x => flag (F a x)) H

variable (d : Data X) {s i r c : X → Nat}

theorem Data.passes : Calc d.state (fun x => (d.p x).p) :=
  (((Calc.k _ 10).mul d.vars).add (Calc.k _ 1)).add ((Calc.k _ 14).mul d.ell)

theorem Data.last : Calc d.state (fun x => finish (d.p x)) :=
  ((Calc.k _ 3).mul ((((Calc.k _ 3).mul d.vars).add d.ell).add (Calc.k _ 1))).add (Calc.k _ 3)

theorem Data.shape (hs : Calc d.state s) :
    Choice d.state (fun x => style (d.p x) (s x)) := by
  intro F h
  have rem := hs.mod (Calc.k _ 3)
  have a := (rem.eq (Calc.k _ 2)).ite (h .up) (h .test)
  have b := (rem.eq (Calc.k _ 1)).ite (h .down) a
  have e := (hs.eq d.last).ite (h .down) b
  apply ((hs.eq (Calc.k _ 0)).ite (h .up) e).congr
  intro x
  simp only [style]
  repeat' first | split | rfl

theorem Data.actualBlock (hs : Calc d.state s) (hi : Calc d.state i) :
    Choice d.state (fun x => actual (d.p x) (s x) (i x)) := by
  have hk := (hs.div (Calc.k _ 3)).sub (Calc.k _ 1)
  let B (b : Shape) (a : Letter) : Block :=
    match b with
    | .up => .G
    | .down => .g
    | .test => a.block
  intro F h
  have g := d.shape hs (fun b x => F (B b ((d.p x).tile (testNo (s x)) (i x))) x)
    (fun b => d.letter hk hi (fun a x => F (B b a) x) (fun a => h _))
  apply g.congr
  intro x
  unfold actual
  cases style (d.p x) (s x) <;> rfl

theorem Data.width (hs : Calc d.state s) (hi : Calc d.state i) :
    Calc d.state (fun x => widthAt (d.p x) (s x) (i x)) :=
  d.actualBlock hs hi (fun b _ => b.south.length) (fun b => Calc.k _ b.south.length)

theorem Data.passLength (hi : Calc d.state i) :
    Calc d.state (fun x => Columns.length (d.p x) (i x)) :=
  (d.last.add (Calc.k _ 1)).sum (f := fun x => widths (d.p x) (i x))
    (d.more.width (Calc.index d.state) hi.up)

theorem Data.ncols : Calc d.state (fun x => columns (d.p x)) :=
  d.passes.sum (f := fun x => Columns.length (d.p x)) (d.more.passLength (Calc.index d.state))

structure Address (ρ : X → State) (a : X → Cell) : Prop where
  slot : Calc ρ (fun x => (a x).s)
  pass : Calc ρ (fun x => (a x).i)
  offset : Calc ρ (fun x => (a x).a)

theorem Data.localAddress (hr : Calc d.state r) (hc : Calc d.state c) :
    Address d.state (fun x => localCell (d.p x) (r x) (c x)) := by
  have e := d.passes.locate (f := fun x => Columns.length (d.p x)) hc
    (d.more.passLength (Calc.index d.state))
  let v (x : X) := Columns.locate (Columns.length (d.p x)) (d.p x).p (c x)
  have a : Calc d.state (fun x => (v x).1) := e.1
  have b : Calc d.state (fun x => (v x).2) := e.2
  have z : Calc d.state (fun x => rev (v x).1 (Columns.length (d.p x) (v x).1) (v x).2) :=
    ((a.mod (Calc.k _ 2)).eq (Calc.k _ 0)).ite b
      (((d.passLength a).sub (Calc.k _ 1)).sub b)
  have w := (d.last.add (Calc.k _ 1)).locate (f := fun x => widths (d.p x) (v x).1)
    z (d.more.width (Calc.index d.state) a.up)
  exact ⟨w.1,a,(hr.mul (d.width w.1 a)).add w.2⟩

end ThreeRows.Bounded
