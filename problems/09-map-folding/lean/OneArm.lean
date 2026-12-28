import VisitPaths

/-! Each visit starts and ends at the same arm of a step.
Two visits to this arm are disjoint or coincide. A competing
hinge must put its terminal in the open interval of ranks. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y u w : Nat}

def slot (r : Road) (p m i x : Nat) :=
  (p=i ∧ m=x) ∨ (r.transit p i ∧ r.contains m x)

structure Passage (r : Road) (p m i j : Nat) : Prop extends r.Visit p i j where
  left : r.slot p m i (i+1)
  right : r.slot p m j j

structure InsidePass (r : Road) (p m i j : Nat) : Prop extends r.Passage p m i j where
  into : r.transit p i
  out : r.transit p j

theorem slot.unique (b : r.slot p m i x) (d : r.slot p m i y)
    (t : r.Twig p) (g : r.Good) (a : limb p m)
    (l : i<r.len) (h : limb i x) (u : limb i y) : x=y := by
  rcases b with ⟨e,e1⟩|⟨f,f1⟩ <;> rcases d with ⟨w,w1⟩|⟨z,z1⟩
  · omega
  · exact (z.diff e).elim
  · exact (f.diff w).elim
  have v := g.two_limbs t.within l t.pulse f a
  rcases h with rfl|rfl <;> rcases u with rfl|rfl <;> first | rfl | exact (v ⟨f1,z1⟩).elim |
    exact (v ⟨z1,f1⟩).elim

theorem slot.under (b : r.slot p m i x) (d : r.transit p i) : r.contains m x :=
  (b.resolve_left (fun h => d.diff h.1)).2

theorem Passage.separate (h : r.Passage p m i j) (b : r.Passage p m x y)
    (t : r.Twig p) (g : r.Good) (a : limb p m) :
    i=x ∧ j=y ∨ j<x ∨ y<i := by
  have e := h.lt
  have f := b.lt
  have d : x≠j := by
    intro q;subst x
    have := b.left.unique h.right t g a h.last (.inr rfl) (.inl rfl)
    omega
  have w : y≠i := by
    intro q;subst y
    have := h.left.unique b.right t g a b.last (.inr rfl) (.inl rfl)
    omega
  have g1 : ¬(i<x ∧ x<j) := fun l => h.gap x l.1 l.2 b.firstHit
  have g2 : ¬(i<y ∧ y<j) := fun l => h.gap y l.1 l.2 b.lastHit
  have g3 : ¬(x<i ∧ i<y) := fun l => b.gap i l.1 l.2 h.firstHit
  have g4 : ¬(x<j ∧ j<y) := fun l => b.gap j l.1 l.2 h.lastHit
  omega

def betweenEnds (r : Road) (i j x : Nat) :=
  inside (r.wall (i+1) false) (r.wall j false) x

theorem InsidePass.under (b : r.InsidePass p m i j)
    (h : r.betweenEnds i j x) : r.lo m<x ∧ x<r.hi m := by
  have u := within_wall (b.left.under b.into) false
  have v := within_wall (b.right.under b.out) false
  unfold betweenEnds inside at h
  omega

theorem InsidePass.third (b : r.InsidePass p m i j) (t : r.Twig p)
    (g : r.Good) (l : k<r.len)
    (q : r.transit p k) (d : k≠i) (e : k≠j)
    (v : limb k u) (h : r.betweenEnds i j (r.wall u true)) :
    r.betweenEnds i j (r.wall u false) := by
  have w := b.lt
  have j0 := b.last
  have i0 : i<r.len := by omega
  have i1 : u≠i+1 := v.disjoint (.inr rfl) (q.1.symm.trans b.into.1) d
  have j1 : u≠j := v.disjoint (.inl rfl) (q.1.symm.trans b.out.1) e
  have d1 := (t.leaves _ l q).excludes g t.within t.pulse i0 q b.into d v (.inr rfl)
  have d2 := (t.leaves _ l q).excludes g t.within t.pulse j0 q b.out e v (.inl rfl)
  have r1 : Apart (r.wall u false) (r.wall u true) (r.wall (i+1) false) (r.wall j false) := by
    unfold Apart
    rw [through_wall g (v.bound l) i0 i1,through_wall g (v.bound l) (Nat.le_of_lt j0) j1]
    exact ⟨fun f => (d1 f).elim,fun f => (d2 f).elim⟩
  have r2 := swap r1 (g.ne (v.bound l) i0 (.inl i1))
    (g.ne (v.bound l) (Nat.le_of_lt j0) (.inl j1)) (g.ne (v.bound l) i0 (.inl i1))
    (g.ne (v.bound l) (Nat.le_of_lt j0) (.inl j1))
  exact r2.mpr h

theorem InsidePass.obstacle (b : r.InsidePass p m i j) (t : r.Twig p)
    (g : r.Good) (a : limb p m) (f : ¬r.freePair i j) :
    ∃ k u, k<r.len ∧ k≠i ∧ k≠j ∧ r.transit p k ∧ limb k u ∧ r.slot p m k u ∧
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
  have y0 := t.site_pair g b.into b.out u1 o k l q1 d e r0 h
  have c1 := (t.leaves _ u1 b.into).test g l q.symm d (.inr rfl) r0 false
  have c2 := (t.leaves _ o b.out).test g l q2 e (.inl rfl) r0 false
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
  have z : r.betweenEnds i j (r.wall u false) := by
    cases r0
    · exact w
    exact b.third t g l y0 d e v w
  have v1 : m≠u := a.disjoint v y0.1 y0.diff
  have e1 : r.contains m u := by
    rw [← through_wall (a:=false) g (a.bound t.within) (v.bound l) v1,within]
    exact b.under z
  exact conflict ⟨k,u,l,d,e,y0,v,.inr ⟨y0,e1⟩,z⟩

#print axioms InsidePass.obstacle


end Morgan.Bank.Road
