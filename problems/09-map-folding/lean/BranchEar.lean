import BranchWalls

/-! Use the first child above a competing wall. This makes it enough to
pair immediate children on the chosen arm. A descendant need not itself
end one of the selected passages. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m x y u v : Nat}

theorem InsidePass.parentWall (b : r.InsidePass p m i j) (t : r.Branch p)
    (di : r.Direct p i) (dj : r.Direct p j) (ti : r.Tip i) (tj : r.Tip j)
    (g : r.Good) (a : limb p m) (f : ¬r.freePair i j) :
    ∃ k u, k<r.len ∧ k≠i ∧ k≠j ∧ r.Direct p k ∧ limb k u ∧ r.slot p m k u ∧
      r.betweenEnds i j (r.wall u false) := by
  apply Classical.byContradiction
  intro conflict
  apply f
  intro k l q d e r0
  apply Classical.byContradiction
  intro h
  have s := b.lt
  have o := b.last
  have u1 : i<r.len := by omega
  have q1 := b.into.1.trans q.symm
  have q2 := b.out.1.symm.trans q1
  have y0 := t.enclosed g b.into b.out ti tj k l q1 d e r0 h
  have c1 := ti.test g l q.symm d (.inr rfl) r0 false
  have c2 := tj.test g l q2 e (.inl rfl) r0 false
  have m1 : ¬Apart (r.wall (i+1) false) (r.wall j false) (r.wall k r0) (r.wall (k+1) r0) := by
    intro w1
    apply h
    apply c1.trans
    apply Iff.trans _ c2.symm
    apply swap w1 <;> apply g.ne <;> first | omega | exact .inl (by omega)
  have found : ∃ u, limb k u ∧ r.betweenEnds i j (r.wall u r0) := by
    by_cases x : r.betweenEnds i j (r.wall k r0)
    · exact ⟨k,.inl rfl,x⟩
    by_cases y : r.betweenEnds i j (r.wall (k+1) r0)
    · exact ⟨k+1,.inr rfl,y⟩
    exact (m1 ⟨fun z => (x z).elim,fun z => (y z).elim⟩).elim
  obtain ⟨u,v,w⟩ := found
  obtain ⟨z,y,o1,o2,o3,o4,o5,o6⟩ := t.wall_lift g di dj l y0 v d e ti tj r0 w
  have v1 : m≠y := a.disjoint o5 o4.1.1 o4.1.diff
  have e1 : r.contains m y := by
    rw [← through_wall (a:=false) g (a.bound t.within) (o5.bound o1) v1,within]
    exact b.under o6
  exact conflict ⟨z,y,o1,o2,o3,o4,o5,.inr ⟨o4.1,e1⟩,o6⟩

structure Useful (r : Road) (p m i j : Nat) : Prop extends r.InsidePass p m i j where
  firstChild : r.Direct p i
  lastChild : r.Direct p j
  beginLeaf : r.Tip i
  endLeaf : r.Tip j
  quiet : r.negativeGap i j

/-- Select the passages on an arm such that the passage containing the
parent is the only one allowed to use a nonleaf. -/
structure Selected (r : Road) (p m : Nat) : Prop extends r.Fan p where
  arm : limb p m
  cover : ∀ k, k<r.len → r.Direct p k → ∃ x y, r.Passage p m x y ∧ (x=k ∨ y=k) ∧
    (r.InsidePass p m x y → r.Useful p m x y)

theorem Useful.shorter (b : r.Useful p m i j) (t : r.Branch p)
    (g : r.Good) (a : limb p m) (z : r.Selected p m) (f : ¬r.freePair i j) :
    ∃ x y, r.Useful p m x y ∧ r.widthOf x y < r.widthOf i j := by
  obtain ⟨k,u,l,d,e,q,h,w,h1⟩ := b.parentWall t b.firstChild b.lastChild b.beginLeaf b.endLeaf g a f
  obtain ⟨x,y,s,f1,ok⟩ := z.cover k l q
  have apart : j<x ∨ y<i := (b.toPassage.branchSeparate s t g a).resolve_left (by omega)
  have eq := b.toVisit.branchPlanar s.toVisit apart t g
  have hit : r.betweenEnds i j (r.wall (x+1) false) ∧
      r.betweenEnds i j (r.wall y false) := by
    rcases f1 with rfl|rfl
    · have e1 := w.branchUnique s.left t g a l h (.inr rfl)
      subst u
      exact ⟨h1,eq.mp h1⟩
    have e1 := w.branchUnique s.right t g a l h (.inl rfl)
    subst u
    exact ⟨eq.mpr h1,h1⟩
  have only (v w : Nat) (u : r.slot p m v w)
      (d : r.betweenEnds i j (r.wall w false)) : r.transit p v := by
    rcases u with ⟨_,e2⟩|⟨e2,_⟩
    · have u1 := b.under d
      rw [← e2] at u1
      unfold lo hi at u1
      omega
    exact e2
  refine ⟨x,y,ok ⟨s,only _ _ s.left hit.1,only _ _ s.right hit.2⟩,?_⟩
  unfold widthOf
  unfold betweenEnds inside at hit
  omega

theorem Useful.innerEar (b : r.Useful p m i j) (t : r.Branch p)
    (g : r.Good) (a : limb p m) (z : r.Selected p m) :
    ∃ x y, r.Useful p m x y ∧ r.freePair x y := by
  generalize e : r.widthOf i j=n
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    by_cases q : r.freePair i j
    · exact ⟨i,j,b,q⟩
    obtain ⟨x,y,h,d⟩ := b.shorter t g a z q
    exact ih _ (show r.widthOf x y<n by omega) h rfl

#print axioms Useful.innerEar

end Morgan.Bank.Road
