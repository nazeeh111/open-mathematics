import OuterArm

/-! On an isolated side every intermediate straight step is negative
and has no parent. In particular it cannot pass through the chosen step. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m x y : Nat}

structure Isolated (r : Road) (p : Nat) : Prop extends r.Fan p where
  quiet : ∀ i, i<r.len → r.straight i → r.dir i=true →
    r.flux p i≠0 → r.flux p (i+1)≠0 → False

theorem Latest.isolated (f : r.Latest p k) (c : r.Core) : r.Isolated p :=
  ⟨f.toFan,fun _ l u t => f.from_one c l u t⟩

theorem Isolated.negative (f : r.Isolated p) (l : i<r.len) (a : r.straight i)
    (b : r.flux p i≠0) (d : r.flux p (i+1)≠0) : r.dir i=false := by
  cases v : r.dir i
  · rfl
  exact (f.quiet _ l a v b d).elim

theorem Isolated.root (f : r.Isolated p) (c : r.Core) (l : i<r.len)
    (a : r.straight i) (b : r.flux p i≠0) (d : r.flux p (i+1)≠0)
    (u : k<r.len) (s : r.straight k) (q : r.Direct k i) : False := by
  have t := f.negative l a b d
  have e (x : Nat) (h : limb k x) : r.dir k=true ∧ r.flux p x≠0 := by
    obtain ⟨y,w,j⟩ := q.1.both h
    have g : r.Door k i x y := ⟨u,l,s,q,h,w,j⟩
    have z := f.toFan.door c g
    rw [h.constant s,w.constant a,if_pos t] at z
    have y0 : r.flux p y≠0 := by
      rcases w with rfl|rfl
      · exact b
      exact d
    split at z
    · exact ⟨by assumption,by rwa [z]⟩
    exact (y0 z.symm).elim
  exact f.quiet _ u s (e k (.inl rfl)).1 (e k (.inl rfl)).2 (e _ (.inr rfl)).2

/-- Consecutive family contacts with nonzero flux between them. -/
structure Excursion (r : Road) (p i j : Nat) : Prop where
  lt : i<j
  last : j<r.len
  enter : r.inFan p i
  leave : r.inFan p j
  middle : ∀ k, i<k → k<j → ¬r.inFan p k
  active : r.flux p (i+1)≠0

theorem Excursion.beyond (b : r.Excursion p i j) (l : i<x) (u : x≤j) :
    r.flux p x≠0 := by
  rw [← flux_span l (fun k v a => b.middle k v (by omega))]
  exact b.active

theorem Excursion.quiet (b : r.Excursion p i j) (f : r.Isolated p) :
    r.negativeGap i j := by
  intro k h w a
  exact f.negative (Nat.lt_trans w b.last) a (b.beyond h (by omega)) (b.beyond (by omega) w)

theorem Excursion.visit (b : r.Excursion p i j) (f : r.Isolated p) (c : r.Core) :
    r.Visit p i j := by
  refine ⟨b.lt,b.last,b.enter.touched,b.leave.touched,?_⟩
  intro k h w a
  have d := a.resolve_left (fun e => b.middle k h w (.inl e))
  obtain ⟨z,y,u,q⟩ := c.good.parent f.within f.pulse d
  have l := Nat.lt_trans w b.last
  exact f.root c l (c.good.child f.within l f.pulse d.2)
    (b.beyond h (by omega)) (b.beyond (by omega) w) y u q

theorem Isolated.cover (f : r.Isolated p) (c : r.Core)
    (t : r.OuterArm p m) (l : k<r.len) (v : r.Direct p k) :
    ∃ i j, r.Passage p m i j ∧ (i=k ∨ j=k) ∧ r.Excursion p i j := by
  obtain ⟨x,a,b⟩ := v.1.both t.arm
  have e := (t.side k x l (.inr v) a).mpr (.inr ⟨v.1,b⟩)
  obtain ⟨i,j,l1,l2,l3,d1,d2,w⟩ := f.toFan.around_flux c (a.bound l) e
  have s : r.flux p (i+1)=r.flux p x :=
    flux_span l1 (fun y h u => w _ h (by omega))
  have q : r.flux p x=r.flux p j :=
    flux_span l2 (fun y h u => w _ (by omega) u)
  have d : i=k ∨ j=k := by
    have g : ¬ (i<k ∧ k<j) := fun h => w k h.1 h.2 (.inr v)
    unfold limb at a
    omega
  have u : r.Excursion p i j := ⟨by omega,l3,d1,d2,w,by rwa [s]⟩
  refine ⟨i,j,⟨u.visit f c,?_,?_⟩,d,u⟩
  · exact (t.side i (i+1) (by omega) d1 (.inr rfl)).mp u.active
  exact (t.side j j l3 d2 (.inl rfl)).mp (by rwa [← q])

#print axioms Isolated.cover
end Morgan.Bank.Road
