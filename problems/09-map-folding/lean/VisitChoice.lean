import TwigSide
import RankEar

/-! The visits on the nonzero side cover all the leaf crossings.
We need no assumption that an open end can be closed by a new hinge. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y u v : Nat}

theorem pick_first (P : Nat → Prop) (h : ∃ z, P z) :
    ∃ z, P z ∧ ∀ y, y<z → ¬P y := by
  obtain ⟨z,s⟩ := h
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases w : ∃ y, y<z ∧ P y
    · obtain ⟨y,l,e⟩ := w
      exact ih _ l e
    exact ⟨z,s,fun y l e => w ⟨y,l,e⟩⟩

theorem Twig.around_cut (t : r.Twig p) (c : r.Core) (l : x≤r.len) (b : r.wind x p≠0) :
    ∃ i j, i<x ∧ x≤j ∧ j<r.len ∧ r.jump p i ∧ r.jump p j ∧
      ∀ k, i<k → k<j → ¬r.jump p k := by
  have left : ∃ h, h<x ∧ r.jump p h := by
    apply Classical.byContradiction
    intro q
    apply b
    rw [← t.still c (Nat.zero_le _) (fun j _ w e => q ⟨j,w,e⟩),wind_zero]
  have right : ∃ h, x≤h ∧ h<r.len ∧ r.jump p h := by
    apply Classical.byContradiction
    intro q
    apply b
    rw [t.still c l (fun j y w e => q ⟨j,y,w,e⟩),wind_end t.within]
  obtain ⟨i,u,f,e⟩ := last_before (r.jump p) left
  obtain ⟨j,⟨v,z,g⟩,w⟩ := pick_first (fun h => x≤h ∧ h<r.len ∧ r.jump p h) right
  refine ⟨i,j,u,v,z,f,g,?_⟩
  intro k a b d
  by_cases y : k<x
  · have := e k y d;omega
  exact w k b ⟨by omega,by omega,d⟩

theorem Twig.to_visit (t : r.Twig p) (c : r.Core)
    (l : i<j) (v : j<r.len) (d : r.jump p i) (e : r.jump p j)
    (w : ∀ k, i<k → k<j → ¬r.jump p k) : r.Visit p i j := by
  refine ⟨l,v,d.hit,e.hit,?_⟩
  intro k y z h
  rcases h with rfl0|h
  · subst k
    cases q : r.dir p
    · have r1 := d.resolve_left (fun f => by have := f.1;omega)
      have r2 := e.resolve_left (fun f => by have := f.1;omega)
      have b := t.port c (by omega) r1
      have g := c.inner_child (t.leaves _ (by omega) r1) (t.leaves _ v r2)
        y z t.pulse q (by omega) b.1
      exact Nat.lt_irrefl _ g.2.1
    exact w _ y z (.inl ⟨rfl,q⟩)
  exact w _ y z (.inr h)

theorem FarArm.covered (t : r.FarArm p m) (c : r.Core) : r.CoveredArm p m := by
  intro k l v
  obtain ⟨x,a,b⟩ := v.both t.arm
  have e := (t.activeSide k x l (.inr v) a).mpr (.inr ⟨v,b⟩)
  obtain ⟨i,j,l1,l2,l3,d1,d2,w⟩ := t.toTwig.around_cut c (a.bound l) e
  have s : r.wind (i+1) p=r.wind x p :=
    t.toTwig.still c l1 (fun y h u => w _ h (by omega))
  have q : r.wind x p=r.wind j p :=
    t.toTwig.still c l2 (fun y h u => w _ (by omega) u)
  have d : i=k ∨ j=k := by
    have g : ¬ (i<k ∧ k<j) := fun h => w k h.1 h.2 (.inr v)
    unfold limb at a
    omega
  refine ⟨i,j,⟨t.toTwig.to_visit c (by omega) l3 d1 d2 w,?_,?_⟩,d⟩
  · exact (t.activeSide i (i+1) (by omega) d1 (.inr rfl)).mp (by rwa [s])
  exact (t.activeSide j j l3 d2 (.inl rfl)).mp (by rwa [← q])

theorem InsidePass.beyond (s : r.InsidePass p m i j) (t : r.FarArm p m)
    (c : r.Core) (l : i<x) (u : x≤j) : r.wind x p≠0 := by
  have z := Nat.lt_trans s.lt s.last
  have y := (t.activeSide i (i+1) z (.inr s.into) (.inr rfl)).mpr s.left
  rw [← t.toTwig.still c l]
  · exact y
  exact fun k v a w => s.gap k v (by omega) w.hit

theorem Twig.peel (t : r.Twig p) (c : r.Core) (w : ∀ i j, ¬r.Only i j)
    (d : ∀ i, i<r.len → r.straight i → r.dir i=true →
      r.wind i p≠0 → r.wind (i+1) p≠0 → False)
    (ih : ActiveBefore r.len) : r.Paper := by
  obtain ⟨m,h⟩ := t.far c
  apply (h.covered c).reduce t c h.arm w _ ih
  intro i j s _ k l u a
  cases e : r.dir k
  · rfl
  exact (d k (Nat.lt_trans u s.last) a e (s.beyond h c l (by omega))
    (s.beyond h c (by omega) u)).elim

#print axioms Twig.peel


end Morgan.Bank.Road
