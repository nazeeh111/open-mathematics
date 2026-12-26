import SiblingEnds

/-! Minimize the distance between two walls in the same arm. Any
separating hinge supplies an even closer wall in that arm. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y w : Nat}

structure Twig (r : Road) (p : Nat) : Prop where
  within : p<r.len
  pulse : r.straight p
  some : ∃ i, i<r.len ∧ r.transit p i
  leaves : ∀ i, i<r.len → r.transit p i → r.Tip i

def site (r : Road) (p i x : Nat) :=
  ∃ u, limb i u ∧ r.contains p u ∧ ∃ a, r.wall u a=x

theorem site.inside (s : r.site p i x) : r.lo p < x ∧ x < r.hi p := by
  obtain ⟨u,_,q,a,rfl⟩ := s
  exact within_wall q a

theorem transit.place (d : r.transit p i) : ∃ x, r.site p i x := by
  obtain ⟨y,w,q⟩ := d.both (a:=p) (.inl rfl)
  exact ⟨_,y,w,q,false,rfl⟩

theorem site.ne (x0 : r.site p i x) (y0 : r.site p j y) (g : r.Good)
    (l : i < r.len) (u : j < r.len) (f : i%2=j%2) (h : i≠j) : x≠y := by
  obtain ⟨b,v,_,a,rfl⟩ := x0
  obtain ⟨d,z,_,e,rfl⟩ := y0
  exact g.ne (v.bound l) (z.bound u) (.inl (v.disjoint z f h))

theorem site.obstacle (tx : r.site p i x) (ty : r.site p j y)
    (v : r.Twig p) (g : r.Good) (h : k<r.len) (q : p%2=k%2) (arm : limb k m)
    (a : Bool) (w : x < r.wall m a ∧ r.wall m a < y) (z : r.transit p k) :
    r.site p k (r.wall m a) := by
  have f := tx.inside
  have d := ty.inside
  have b := arm.bound h
  have e := v.within
  have u := z.diff
  have x0 : p≠m := by unfold limb at arm;omega
  refine ⟨m,arm,?_,a,rfl⟩
  rw [← through_wall (a:=a) g (by omega) b x0,within]
  omega

theorem Twig.site_pair (v : r.Twig p) (g : r.Good)
    (d : r.transit p i) (h : r.transit p j)
    (l : i<r.len) (u : j<r.len) (k : Nat) (b : k<r.len)
    (q : p%2=k%2) (s : k≠i) (t : k≠j) (a : Bool)
    (e : ¬ Apart (r.wall k a) (r.wall (k+1) a) (r.wall i false) (r.wall j false)) :
    r.transit p k := by
  by_cases f : k=p
  · subst k
    apply False.elim
    apply e
    obtain ⟨w,w1,w2⟩ := d.both (a:=p) (.inl rfl)
    obtain ⟨z,z1,z2⟩ := h.both (a:=p) (.inl rfl)
    have bx := within_wall w2 false
    have by1 := within_wall z2 false
    have w3 := (v.leaves _ l d).test g v.within d.1.symm s w1 a false
    have z3 := (v.leaves _ u h).test g v.within h.1.symm t z1 a false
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

end Morgan.Bank.Road
