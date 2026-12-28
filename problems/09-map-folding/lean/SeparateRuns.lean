import BranchRepetition
import ParentRepetition

/-! Distinct runs must repeat their lower values in any unsuccessful
isolated family. This gives a sufficient condition for a reduction using
only the cut coordinates and their first differences. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m x y : Nat}

theorem Excursion.excludes (b : r.Excursion p i j) (d : r.Direct p i)
    (e : r.Direct p j) (a : limb p m) : ¬(i<m ∧ m≤j) := by
  intro q
  have y : ¬(i<p ∧ p<j) := fun v => b.middle p v.1 v.2 (.inl rfl)
  have z := d.1.diff
  have w := e.1.diff
  unfold limb at a
  omega

theorem Excursion.separate_parent (b : r.Excursion p i j) (f : r.Fan p) (c : r.Core)
    (d : r.Direct p i) (e : r.Direct p j) (a : limb p m) (t : r.nextTo p m y)
    (l : i<x) (u : x≤j) : ¬r.InRun x y := by
  intro v
  have q := b.within_run f c l u v
  apply b.excludes d e a
  rcases t with rfl|⟨k,w,_,z,s,o,h⟩
  · exact q
  have ni : k≠i := by rintro rfl;exact no_self _ _ (z.1.trans d.1)
  have nj : k≠j := by rintro rfl;exact no_self _ _ (z.1.trans e.1)
  unfold limb at h o
  have v1 := b.lt
  have v2 := b.last
  have y1 := s i (by omega) (f.straight c.good (by omega) b.enter)
  have y2 := s j v2 (f.straight c.good v2 b.leave)
  omega

def SeparateRepeats (r : Road) (p : Nat) : Prop :=
  ∃ x y, x≤r.len ∧ y≤r.len ∧ r.flux p x≠0 ∧ r.flux p y≠0 ∧
    r.Repeated x ∧ r.Repeated y ∧ ¬r.InRun x y

theorem Isolated.repetitions (f : r.Isolated p) (c : r.Core)
    (h : ¬r.PairedLeaves p) : r.SeparateRepeats p := by
  obtain ⟨m,t⟩ := f.toFan.outer c
  obtain ⟨y,g,live,z,w⟩ := t.repetition c
  apply Classical.byContradiction
  intro no
  apply h
  intro i j b a d
  have li := b.enter.resolve_left a
  have lj := b.leave.resolve_left d
  have aux (e : ¬r.Tip i ∨ ¬r.Tip j) : False := by
    obtain ⟨x,l,u,v⟩ := b.repeated f c li lj e
    have := b.last
    exact no ⟨x,y,by omega,g,b.beyond l u,live,v,w,
      b.separate_parent f.toFan c li lj t.arm z l u⟩
  exact ⟨Classical.byContradiction fun q => aux (.inl q),
    Classical.byContradiction fun q => aux (.inr q)⟩

theorem Isolated.remove (f : r.Isolated p) (c : r.Core)
    (h : ¬r.SeparateRepeats p) (ih : ActiveBefore r.len) : r.Paper :=
  f.solve c (Classical.byContradiction fun b => h (f.repetitions c b)) ih

#print axioms Isolated.remove

end Morgan.Bank.Road
