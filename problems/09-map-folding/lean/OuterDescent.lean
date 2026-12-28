import SpanValue

/-! Start at a nonleaf end and follow children outside the range
of the leaves. A zero inner range persists on one aligned arm. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y : Nat}

structure OuterBranch (r : Road) (p : Nat) : Prop extends r.Branch p where
  outside : r.OuterStep p
  plain : ∃ x, limb p x ∧ r.LevelSpan (r.wind x)

theorem Core.first_outer (c : r.Core) (h : ¬r.Tip 0) : r.OuterBranch 0 := by
  refine ⟨⟨c.ends.1,c.first⟩,?_,0,.inl rfl,?_⟩
  · intro i j s _
    left
    by_cases b : i=0
    · subst i; contradiction
    omega
  intro i j _ _ k _ _ _
  rw [wind_zero,wind_zero]

theorem Core.last_outer (c : r.Core) (h : ¬r.Tip (r.len-1)) :
    r.OuterBranch (r.len-1) := by
  have := c.long
  refine ⟨⟨by omega,c.ends.2⟩,?_,r.len,.inr (by omega),?_⟩
  · intro i j _ t
    have := t.within
    by_cases b : j=r.len-1
    · subst j; contradiction
    omega
  intro i j s t k _ l _
  have := t.within
  rw [wind_end (by omega : k<r.len),wind_end s.within]

theorem Core.outer_start (c : r.Core) : ∃ p, r.OuterBranch p := by
  by_cases a : r.Tip 0
  · exact ⟨_,c.last_outer (c.not_both_tips a)⟩
  exact ⟨_,c.first_outer a⟩

theorem OuterBranch.descend (f : r.OuterBranch p) (c : r.Core)
    (l : k<r.len) (e : r.Direct p k) (o : r.OuterStep k) : r.OuterBranch k := by
  obtain ⟨x,b,z⟩ := f.plain
  exact ⟨⟨l,c.good.child f.within l f.pulse e.1.2⟩,o,
    f.outside.next c f.within f.pulse b z l e⟩

theorem OuterBranch.nonleaf (f : r.OuterBranch p) : ∃ k, k<r.len ∧ r.transit p k := by
  apply Classical.byContradiction
  intro no
  exact Tip.not_outer (p:=p) (r:=r)
    ⟨f.within,f.pulse,fun i h q => no ⟨i,h,q⟩⟩ f.outside

structure OuterLast (r : Road) (p : Nat) : Prop extends r.OuterBranch p where
  stop : ∀ k, k<r.len → r.Direct p k → ¬r.OuterStep k

theorem Core.outer_last (c : r.Core) : ∃ p, r.OuterLast p := by
  obtain ⟨p,f⟩ := c.outer_start
  generalize e : r.spanSize p=n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases z : ∃ k, k<r.len ∧ r.Direct p k ∧ r.OuterStep k
    · obtain ⟨k,u,b,t⟩ := z
      have := c.good.smaller_span u b.1
      exact ih _ (by omega : r.spanSize k<n) k (f.descend c u b t) rfl
    exact ⟨p,f,fun k l u y => z ⟨k,l,u,y⟩⟩

theorem OuterLast.negative (f : r.OuterLast p) (c : r.Core)
    (l : k<r.len) (e : r.Direct p k) : r.dir k=false := by
  cases b : r.dir k
  · rfl
  have n : ¬r.Tip k := fun t => Bool.noConfusion (b.symm.trans (t.ground c.active).1)
  exact (f.stop k l e (f.outside.child c f.within f.pulse l e n b)).elim

theorem OuterLast.fan (f : r.OuterLast p) (c : r.Core) (h : r.dir p=true) :
    r.Fan p :=
  ⟨f.within,f.pulse,h,fun _ l e => f.negative c l e⟩

#print axioms Core.outer_last

end Morgan.Bank.Road
