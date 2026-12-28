import BranchWalk

/-! A separating hinge may belong to a grandchild. Pass to the first
child above that hinge, keeping a wall strictly between both terminals. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m u x y v w : Nat}

theorem Branch.enclosed (v : r.Branch p) (g : r.Good)
    (d : r.transit p i) (h : r.transit p j)
    (left : r.Tip i) (right : r.Tip j) (k : Nat) (b : k<r.len)
    (q : p%2=k%2) (s : k≠i) (t : k≠j) (a : Bool)
    (e : ¬ Apart (r.wall k a) (r.wall (k+1) a) (r.wall i false) (r.wall j false)) :
    r.transit p k := by
  have l := left.within
  have u := right.within
  by_cases f : k=p
  · subst k
    apply False.elim
    apply e
    obtain ⟨w,w1,w2⟩ := d.both (a:=p) (.inl rfl)
    obtain ⟨z,z1,z2⟩ := h.both (a:=p) (.inl rfl)
    have bx := within_wall w2 false
    have by1 := within_wall z2 false
    have w3 := left.test g v.within d.1.symm s w1 a false
    have z3 := right.test g v.within h.1.symm t z1 a false
    apply w3.trans
    apply Iff.trans _ z3.symm
    have sep := (g.separated v.within).mp v.pulse
    unfold Below at sep
    have w4 := g.order (Nat.le_of_lt v.within)
    have z4 := g.order v.within
    unfold lo hi at bx by1 sep w4 z4
    unfold inside
    cases a <;> omega
  apply Classical.byContradiction
  intro a1
  have r1 := g.faceTogether (a:=a) (b:=false) v.within l b v.pulse q ⟨f,a1⟩ (.inr d)
  have r2 := g.faceTogether (a:=a) (b:=false) v.within u b v.pulse q ⟨f,a1⟩ (.inr h)
  exact e (r1.1.symm.trans r2.1)


theorem Branch.other (b : r.Branch p) (g : r.Good)
    (l : i<r.len) (q : j<r.len) (d : r.Direct p i) (f : r.transit p j)
    (a : limb i x) (h : limb j y) : ¬r.contains y x := by
  intro e
  obtain ⟨m,t,w⟩ := f.covered h
  exact d.2 _ q f (g.thread b.within l q b.pulse d.1 t h a w e f.1
    (g.child b.within q b.pulse f.2))

private theorem rank_spread {x y a b z : Nat}
    (d : ¬inside a b x) (e : ¬inside a b y)
    (w : inside x y z) (h : min a b ≤ z ∧ z ≤ max a b)
    (f : a≠x) (g : a≠y) (i : b≠x) (j : b≠y) : inside x y a := by
  unfold inside at *
  omega

theorem Branch.wall_lift (t : r.Branch p) (g : r.Good)
    (d : r.Direct p i) (e : r.Direct p j)
    (l : k<r.len) (s : r.transit p k) (h : limb k u) (q : k≠i) (f : k≠j)
    (ti : r.Tip i) (tj : r.Tip j)
    (a : Bool) (w : r.betweenEnds i j (r.wall u a)) :
    ∃ z v, z<r.len ∧ z≠i ∧ z≠j ∧ r.Direct p z ∧ limb z v ∧
      r.betweenEnds i j (r.wall v false) := by
  obtain ⟨z,r0,r1,r2⟩ := g.first_branch l s
  have neq (y : Nat) (q : k≠y) (ty : r.Tip y) : z≠y := by
    rintro rfl
    exact ty.none _ l (r2.resolve_left (Ne.symm q))
  have ni := neq _ q ti
  have nj := neq _ f tj
  obtain ⟨v,o,r3⟩ : ∃ v, limb z v ∧ r.lo v ≤ r.wall u a ∧ r.wall u a ≤ r.hi v := by
    rcases r2 with rfl|r2
    · refine ⟨_,h,?_⟩
      unfold lo hi
      cases a <;> omega
    obtain ⟨v,o,vc⟩ := r2.covered h
    have h1 := within_wall vc a
    exact ⟨_,o,by omega⟩
  refine ⟨_,_,r0,ni,nj,r1,o,?_⟩
  have vi := o.disjoint (.inr rfl) (r1.1.1.symm.trans d.1.1) ni
  have vj := o.disjoint (.inl rfl) (r1.1.1.symm.trans e.1.1) nj
  have nm := t.other g ti.within r0 d r1.1 (.inr rfl) o
  have nq := t.other g tj.within r0 e r1.1 (.inl rfl) o
  have vu := o.bound r0
  have j0 := Nat.le_of_lt tj.within
  rw [← through_wall (a:=false) g vu ti.within vi] at nm
  rw [← through_wall (a:=false) g vu j0 vj] at nq
  have y1 := g.ne (a:=false) (b:=false) vu ti.within (.inl vi)
  have y2 := g.ne (a:=false) (b:=false) vu j0 (.inl vj)
  have y3 := g.ne (a:=true) (b:=false) vu ti.within (.inl vi)
  have y4 := g.ne (a:=true) (b:=false) vu j0 (.inl vj)
  exact rank_spread nm nq w r3 y1 y2 y3 y4

#print axioms Branch.wall_lift
end Morgan.Bank.Road
