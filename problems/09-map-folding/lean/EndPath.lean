import NarrowBranch

/-! Following exterior children from an end keeps the preceding
steps outside every leaf interval. This records the entire descent,
so that an ancestor between two leaves must precede it. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q m x y e : Nat}

structure EndPath (r : Road) (e p : Nat) : Prop where
  edge : e=0 ∨ e=r.len-1
  top : r.OuterBranch e
  here : r.OuterBranch p
  linked : r.touch e p
  above : ∀ k, k<r.len → r.straight k → r.transit k p →
    r.OuterStep k ∨ r.transit k e

theorem Core.first_path (c : r.Core) : ∃ e, r.EndPath e e := by
  by_cases h : r.Tip 0
  · have a := c.last_outer (c.not_both_tips h)
    exact ⟨_,.inr rfl,a,a,.inl rfl,fun _ _ _ d => .inr d⟩
  have a := c.first_outer h
  exact ⟨_,.inl rfl,a,a,.inl rfl,fun _ _ _ d => .inr d⟩

theorem EndPath.down (f : r.EndPath e p) (c : r.Core)
    (l : q<r.len) (d : r.Direct p q) (o : r.OuterStep q) : r.EndPath e q := by
  refine ⟨f.edge,f.top,f.here.descend c l d o,.inr ?_,?_⟩
  · rcases f.linked with rfl|v
    · exact d.1
    exact v.trans d.1
  intro k u s w
  by_cases n : k=p
  · subst k; exact .inl f.here.outside
  exact f.above k u s (d.move_up c f.here.within f.here.pulse l u s n w)

theorem EndPath.last (f : r.EndPath e p) (c : r.Core) :
    ∃ k, r.EndPath e k ∧ r.OuterLast k := by
  generalize z : r.spanSize p=n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases b : ∃ i, i<r.len ∧ r.Direct p i ∧ r.OuterStep i
    · obtain ⟨i,l,d,o⟩ := b
      have := c.good.smaller_span l d.1
      exact ih _ (by omega : r.spanSize i<n) (f.down c l d o) rfl
    exact ⟨p,f,f.here,fun i l d o => b ⟨i,l,d,o⟩⟩

theorem EndPath.back (f : r.EndPath e p) (u : k<r.len)
    (s : r.straight k) (w : r.transit k p) (v : r.EnclosedBy q k) : r.transit k e := by
  obtain ⟨i,j,b,t,_,_,a,h,_⟩ := v
  exact (f.above k u s w).resolve_left (fun o => by have := o i j b t;omega)

theorem OuterLast.inner (f : r.OuterLast p) (l : q<r.len)
    (d : r.Direct p q) (z : ¬r.Tip q) :
    ∃ i j, r.Tip i ∧ r.Tip j ∧ i<q ∧ q<j := by
  apply Classical.byContradiction
  intro no
  apply f.stop _ l d
  intro i j s t
  have a : i≠q := by rintro rfl; contradiction
  have b : j≠q := by rintro rfl; contradiction
  exact Classical.byContradiction fun h => no ⟨i,j,s,t,by omega,by omega⟩

theorem OuterLast.grandchild (f : r.OuterLast p) (c : r.Core)
    (l : q<r.len) (d : r.Direct p q) (u : k<r.len) (v : r.Direct q k) :
    r.dir k=true ∧ ∃ y, limb k y ∧ r.ClearAway k y := by
  obtain ⟨i,j,s,t,a,b⟩ := f.inner l d (fun z => z.none _ u v.1)
  have h := c.good.child f.within l f.pulse d.1.2
  have q1 := f.negative c l d
  have k1 := (c.inner_child s t a b h q1 u v).1
  obtain ⟨m,r1,r2⟩ := f.plain
  obtain ⟨x,z,w⟩ := f.outside.next c f.within f.pulse r1 r2 l d
  obtain ⟨y,o,g⟩ := v.1.both z
  have door : r.Door q k x y := ⟨l,u,h,v,z,o,g⟩
  exact ⟨k1,y,o,(w.away q (z.bound l)).inner c door q1 k1⟩

#print axioms EndPath.last
#print axioms OuterLast.grandchild

end Morgan.Bank.Road
