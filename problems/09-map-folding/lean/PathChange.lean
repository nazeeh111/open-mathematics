import HitPair

/-! A failed visit forces entry to the nonzero side and departure
from it along the same chain of descendants. Neither end of that
chain can lie entirely on the nonzero side. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p q m x y : Nat}

structure Entry (r : Road) (p i j : Nat) : Prop where
  upper : i<r.len
  lower : j<r.len
  step : r.straight i
  child : r.Direct i j
  starts : ¬r.Beyond p i
  ends : r.Beyond p j

theorem Good.enter_to (g : r.Good) (l : i<r.len) (s : r.straight i)
    (h : ¬r.Beyond p i) (u : j<r.len) (v : r.transit i j)
    (stop : r.Beyond p j) :
    ∃ a b, r.touch i a ∧ r.Entry p a b ∧ r.touch b j := by
  generalize z : r.spanSize i=n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    obtain ⟨k,m,d,t⟩ := g.first_branch u v
    by_cases q : r.Beyond p k
    · exact ⟨i,k,.inl rfl,⟨l,m,s,d,h,q⟩,t⟩
    have w := t.resolve_left (by rintro rfl; contradiction)
    have := g.smaller_span m d.1
    obtain ⟨a,b,x,f,r1⟩ := ih _ (by omega : r.spanSize k<n) m
      (g.child l m s d.1.2) q w rfl
    refine ⟨a,b,.inr ?_,f,r1⟩
    rcases x with rfl|x
    · exact d.1
    exact d.1.trans x

theorem Entry.door (d : r.Entry p i j) :
    ∃ x y, r.Door i j x y ∧ r.wind x p=0 ∧ r.wind y p≠0 := by
  have w : ∃ x, limb i x ∧ r.wind x p=0 := by
    by_cases v : r.wind i p=0
    · exact ⟨_,.inl rfl,v⟩
    exact ⟨_,.inr rfl,Classical.byContradiction fun h => d.starts ⟨v,h⟩⟩
  obtain ⟨x,a,b⟩ := w
  obtain ⟨y,l,u⟩ := d.child.1.both a
  exact ⟨x,y,⟨d.upper,d.lower,d.step,d.child,a,l,u⟩,b,d.ends.at_limb l⟩

theorem Twig.not_beyond (t : r.Twig p) (c : r.Core) : ¬r.Beyond p p := by
  cases a : r.dir p
  · intro v
    obtain ⟨i,j,l,u,b,s,z,_⟩ := t.around_cut c (Nat.le_of_lt t.within) v.1
    have r1 := s.resolve_left (fun e => Bool.noConfusion (a.symm.trans e.2))
    have r2 := z.resolve_left (fun e => Bool.noConfusion (a.symm.trans e.2))
    have n := r2.diff
    have y := t.leaves i (by omega) r1
    have w := t.leaves j b r2
    have d := c.inner_child y w l (by omega) t.pulse a y.within (t.port c y.within r1).1
    exact Nat.lt_irrefl i d.2.1
  obtain ⟨m,f⟩ := t.far c
  exact f.edge c t.within (.inl ⟨rfl,a⟩)

theorem Entry.nontip (d : r.Entry p i j) : ¬r.Tip i :=
  fun s => s.none j d.lower d.child.1


#print axioms Twig.not_beyond
#print axioms Good.enter_to

end Morgan.Bank.Road
