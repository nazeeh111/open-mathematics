import TipPair

/-! The obstruction remaining after all twigs in negative intervals have been contracted. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p : Nat}

theorem Good.descend (g : r.Good) (l : i<r.len) (s : r.straight i)
    (v : ∃ j, j<r.len ∧ r.transit i j) :
    ∃ p, r.Twig p ∧ r.touch i p := by
  generalize e : r.spanSize i=n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases d : ∃ j, j<r.len ∧ r.transit i j ∧ ∃ k, k<r.len ∧ r.transit j k
    · obtain ⟨j,u,t,w⟩ := d
      obtain ⟨p,b,h⟩ := ih (r.spanSize j) (by have := g.smaller_span u t;omega)
        u (g.child l u s t.2) w rfl
      refine ⟨p,b,.inr ?_⟩
      rcases h with rfl|h
      · exact t
      exact t.trans h
    refine ⟨i,⟨l,s,v,?_⟩,.inl rfl⟩
    intro j u t
    exact ⟨u,g.child l u s t.2,fun k h z => d ⟨j,u,t,k,h,z⟩⟩

theorem Core.twig (c : r.Core) (l : i<r.len) (s : r.straight i)
    (d : r.level i≠1) : ∃ p, r.Twig p := by
  have v : ∃ j, j<r.len ∧ r.transit i j := by
    apply Classical.byContradiction
    intro e
    exact d (c.active.no_descendants l s (fun j u z => e ⟨j,u,z⟩)).2
  obtain ⟨p,t,_⟩ := c.good.descend l s v
  exact ⟨p,t⟩

def splitTips (r : Road) (p : Nat) :=
  ∃ i j k, i<k ∧ k<j ∧ j<r.len ∧ r.transit p i ∧ r.transit p j ∧
    r.freePair i j ∧ r.straight k ∧ r.dir k=true

theorem Twig.reduction (t : r.Twig p) (c : r.Core) (w : ∀ i j, ¬r.Only i j)
    (ih : ActiveBefore r.len) : r.Paper ∨ r.splitTips p := by
  obtain ⟨i,l,v⟩ := t.some
  have a : ∃ j, j<r.len ∧ r.transit p j ∧ i≠j := by
    apply Classical.byContradiction
    intro f
    apply w p i
    refine ⟨t.within,l,t.pulse,v,?_⟩
    intro k u h
    exact Classical.byContradiction fun b => f ⟨k,u,h,Ne.symm b⟩
  obtain ⟨j,u,m,d⟩ := a
  obtain ⟨x,y,b,l1,u1,h1,h2,z⟩ := t.adjacent c.good l u v m d
  by_cases q : r.splitTips p
  · exact .inr q
  left
  apply t.join c b l1 u1 h1 h2 z _ ih
  intro k g h s
  cases e : r.dir k
  · rfl
  exact (q ⟨x,y,k,g,h,u1,h1,h2,z,s,e⟩).elim

#print axioms Twig.reduction


end Morgan.Bank.Road
