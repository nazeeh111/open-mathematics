import CentralExit
import RimContain

/-! When a positive lowest branch lies between leaves, a failed
reduction forces a different positive step in the same gap.
Its subtree extends strictly past both extreme contacts. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y h m : Nat}

theorem ReturnChild.straddles (z : r.ReturnChild p x y h k)
    (c : r.Core) (t : r.Twig p) (f : r.dir p=true) :
    h<p ∧ p<k ∨ k<p ∧ p<h := by
  have nh : ¬r.Tip h := fun s => s.none k z.bound z.below.1
  have nk : ¬r.Tip k := by
    intro s
    exact Bool.noConfusion (z.pos.symm.trans (s.ground c.active).1)
  have a := z.exit.gap.sides c t z.exit.bound nh
  have b := z.gap.sides c t z.bound nk
  have hp : h≠p := by
    intro n
    exact Bool.noConfusion (z.exit.neg.symm.trans ((congrArg r.dir n).trans f))
  have kp := z.separate
  have s1 := z.exit.live.1
  have no : ¬(h<p ∧ k<p ∨ p<h ∧ p<k) := by
    intro side
    apply z.zeroSide
    rcases side with ⟨u,v⟩|⟨u,v⟩
    · have l := a.1 u
      have w := b.1 v
      exact ⟨fun e => s1 (l.1.trans (w.1.symm.trans e)),
        fun e => s1 (l.1.trans (w.2.symm.trans e))⟩
    have l := a.2 u
    have w := b.2 v
    exact ⟨fun e => s1 (l.1.trans (w.1.symm.trans e)),
      fun e => s1 (l.1.trans (w.2.symm.trans e))⟩
  omega

def ExtendsPast (r : Road) (k x y : Nat) :=
  (∃ u, u<x ∧ r.touch k u) ∧ (∃ v, y<v ∧ v<r.len ∧ r.touch k v)

theorem Residual.wider_branch (d : r.Residual)
    (t : r.Twig p) (f : r.dir p=true) (b : r.Rim p x y)
    (s : r.Tip i) (z : r.Tip j) (l : i<p) (v : p<j) :
    ∃ h k, r.ReturnChild p x y h k ∧ (h<p ∧ p<k ∨ k<p ∧ p<h) ∧ r.ExtendsPast k x y := by
  obtain ⟨m,a⟩ := t.near d.toCore f
  obtain ⟨h,w⟩ := d.all_wide t f b
  obtain ⟨k,c⟩ := w.central d.toCore a b s z l v
  exact ⟨h,k,c,c.straddles d.toCore t f,b.wider a d.toCore c.bound c.pulse c.nonzero⟩

def Widest (r : Road) (p : Nat) :=
  ∃ x y, r.Rim p x y ∧
    ∀ k, k<r.len → r.straight k → r.dir k=true → r.SameGap p k → ¬r.ExtendsPast k x y

theorem Residual.not_widest (d : r.Residual)
    (t : r.Twig p) (f : r.dir p=true)
    (s : r.Tip i) (z : r.Tip j) (l : i<p) (v : p<j) : ¬r.Widest p := by
  rintro ⟨_,_,b,w⟩
  obtain ⟨_,k,c,_,u⟩ := d.wider_branch t f b s z l v
  exact w k c.bound c.pulse c.pos c.gap u

#print axioms Residual.wider_branch
#print axioms Residual.not_widest
end Morgan.Bank.Road
