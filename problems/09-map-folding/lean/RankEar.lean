import OneArm

/-! Among the passages on one arm with two leaf terminals choose one
of minimum rank span. A separating hinge would force a strictly
shorter passage by nonalternation. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y u v : Nat}

def CoveredArm (r : Road) (p m : Nat) :=
  ∀ k, k<r.len → r.transit p k → ∃ x y, r.Passage p m x y ∧ (x=k ∨ y=k)

def widthOf (r : Road) (i j : Nat) :=
  (r.wall (i+1) false - r.wall j false) + (r.wall j false - r.wall (i+1) false)

theorem InsidePass.smaller (b : r.InsidePass p m i j) (t : r.Twig p)
    (g : r.Good) (a : limb p m) (z : r.CoveredArm p m) (f : ¬r.freePair i j) :
    ∃ x y, r.InsidePass p m x y ∧ r.widthOf x y < r.widthOf i j := by
  obtain ⟨k,u,l,d,e,q,h,w,h1⟩ := b.obstacle t g a f
  obtain ⟨x,y,s,f1⟩ := z k l q
  have apart : j<x ∨ y<i := (b.toPassage.separate s t g a).resolve_left (by omega)
  have eq := b.toVisit.planar s.toVisit apart t g
  have hit : r.betweenEnds i j (r.wall (x+1) false) ∧
      r.betweenEnds i j (r.wall y false) := by
    rcases f1 with rfl|rfl
    · have e1 := w.unique s.left t g a l h (.inr rfl)
      subst u
      exact ⟨h1,eq.mp h1⟩
    have e1 := w.unique s.right t g a l h (.inl rfl)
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
  refine ⟨x,y,⟨s,only _ _ s.left hit.1,only _ _ s.right hit.2⟩,?_⟩
  unfold widthOf
  unfold betweenEnds inside at hit
  omega

theorem InsidePass.ear (b : r.InsidePass p m i j) (t : r.Twig p)
    (g : r.Good) (a : limb p m) (z : r.CoveredArm p m) :
    ∃ x y, r.InsidePass p m x y ∧ r.freePair x y := by
  generalize e : r.widthOf i j=n
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    by_cases q : r.freePair i j
    · exact ⟨i,j,b,q⟩
    obtain ⟨x,y,h,d⟩ := b.smaller t g a z q
    exact ih _ (show r.widthOf x y<n by omega) h rfl

theorem Passage.inner_or_parent (s : r.Passage p m i j)
    (w : r.transit p k) (d : i=k ∨ j=k) :
    r.InsidePass p m i j ∨ (i=p ∧ j=k ∨ j=p ∧ i=k) := by
  rcases s.firstHit with h|h
  · exact .inr (.inl ⟨h.symm,d.resolve_left (fun a => w.diff (h.trans a))⟩)
  rcases s.lastHit with v|v
  · exact .inr (.inr ⟨v.symm,d.resolve_right (fun a => w.diff (v.trans a))⟩)
  exact .inl ⟨s,h,v⟩

theorem CoveredArm.pair (z : r.CoveredArm p m) (t : r.Twig p)
    (g : r.Good) (a : limb p m) (w : ∀ i j, ¬r.Only i j) :
    ∃ i j, r.InsidePass p m i j := by
  obtain ⟨i,l,f⟩ := t.some
  obtain ⟨x,y,h,q⟩ := z i l f
  rcases h.inner_or_parent f q with t1|h1
  · exact ⟨x,y,t1⟩
  apply Classical.byContradiction
  intro e
  apply w p i
  refine ⟨t.within,l,t.pulse,f,?_⟩
  intro j b c
  obtain ⟨u,v,s,q1⟩ := z j b c
  rcases s.inner_or_parent c q1 with t1|s1
  · exact (e ⟨u,v,t1⟩).elim
  have := h.separate s t g a
  have := h.lt
  have := s.lt
  omega

theorem CoveredArm.reduce (z : r.CoveredArm p m) (t : r.Twig p)
    (c : r.Core) (a : limb p m) (w : ∀ i j, ¬r.Only i j)
    (d : ∀ i j, r.InsidePass p m i j → r.freePair i j → r.negativeGap i j)
    (ih : ActiveBefore r.len) : r.Paper := by
  obtain ⟨i,j,b⟩ := z.pair t c.good a w
  obtain ⟨x,y,f,g⟩ := b.ear t c.good a z
  exact t.join c f.lt (Nat.lt_trans f.lt f.last) f.last f.into f.out g (d x y f g) ih

#print axioms CoveredArm.reduce


end Morgan.Bank.Road
