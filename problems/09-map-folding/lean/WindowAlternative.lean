import WindowContour
import PrimitiveMarks

/-! The central part of an interval without a return is always
one of the admissible smaller intervals. This leaves a numerical
condition on the two ends. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


theorem PrimitiveWindow.interior_test (w : r.PrimitiveWindow i j)
    (c : r.Core) (u : r.Raised i j) : r.WindowTest (i+1) j :=
  u.interior_test c (w.inset c)

theorem Stuck.primitive_failure (w : r.Stuck i j) (d : r.Residual)
    (s : r.PrimitiveWindow i j) :
    r.dir i≠r.dir j ∧ r.weight j = -r.weight i ∧
    r.read i (i+1)=r.read j (j+1) ∧
    (r.level j≠r.level i+1 ∨
     energy (marks (r.level (i+1)) (r.letters (i+1) (j-(i+1))))≠0) := by
  have f := w.no_peel d (s.interior_test d.toCore w.toRaised)
  obtain ⟨q,h|⟨t,m⟩⟩ := s.terminal_data d.toCore
  · exact False.elim (f (.inl h))
  refine ⟨t,q,m,?_⟩
  by_cases y : r.level j=r.level i+1
  · exact .inr (fun z => f (.inr ⟨m,y,z⟩))
  exact .inl y

theorem Stuck.alternative (w : r.Stuck i j) (d : r.Residual) :
    (∃ x, i<x ∧ x≤j ∧ r.EqualOn i j x i) ∨
    (r.dir i≠r.dir j ∧ r.weight j = -r.weight i ∧
    r.read i (i+1)=r.read j (j+1) ∧
    (r.level j≠r.level i+1 ∨
     energy (marks (r.level (i+1)) (r.letters (i+1) (j-(i+1))))≠0)) := by
  by_cases h : ∃ x, i<x ∧ x≤j ∧ r.EqualOn i j x i
  · exact .inl h
  exact .inr (w.primitive_failure d
    ⟨w.toWindow,w.lt d.active,fun x l u e => h ⟨x,l,u,e⟩⟩)

theorem Core.inside_window (c : r.Core) : r.WindowTest 1 (r.len-1) := by
  have b := c.bound
  have h : r.PrimitiveWindow 0 (r.len-1) := by
    refine ⟨c.full_window.toWindow,by omega,?_⟩
    intro x l u g
    apply c.full_window.clear x l u
    intro k a t p
    rw [g k a t p,g 0 (Nat.le_refl _) (Nat.zero_le _) c.first,wind_zero,wind_zero]
  exact h.interior_test c c.full_window

#print axioms Core.inside_window
#print axioms Stuck.alternative
end Morgan.Bank.Road
