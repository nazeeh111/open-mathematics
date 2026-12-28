import BranchWalk

/-! The flux of a positive step and its negative children distinguishes
its two arms, even if those children have further descendants. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m x y : Nat}

theorem inFan.touched (a : r.inFan p i) : r.touch p i := a.imp_right And.left

theorem inFan.place (a : r.inFan p i) (h : limb i x) :
    ∃ m, limb p m ∧ r.slot p m i x := by
  rcases a with rfl|v
  · exact ⟨x,h,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨m,b,e⟩ := v.1.covered h
  exact ⟨m,b,.inr ⟨v.1,e⟩⟩

theorem Fan.value (f : r.Fan p) (c : r.Core) (l : i<r.len)
    (a : r.inFan p i) (b : limb p m) (h : limb i x) (s : r.slot p m i x) :
    r.flux p x=r.flux p m := by
  rcases s with ⟨_,w⟩|⟨q,e⟩
  · rw [w]
  have d := a.resolve_left q.diff
  have z : r.Door p i m x := ⟨f.within,l,f.pulse,d,b,h,e⟩
  have u := (b.constant f.pulse).trans f.positive
  have v := (h.constant (c.good.child f.within l f.pulse q.2)).trans (f.branches _ l d)
  have t := f.door c z
  rwa [if_pos u,if_pos v,eq_comm] at t

structure OuterArm (r : Road) (p m : Nat) : Prop extends r.Fan p where
  arm : limb p m
  side : ∀ i x, i<r.len → r.inFan p i → limb i x →
    (r.flux p x≠0 ↔ r.slot p m i x)

theorem Fan.outer (f : r.Fan p) (c : r.Core) : ∃ m, r.OuterArm p m := by
  obtain ⟨i,v⟩ := f.first
  have l := v.1
  have q := v.2.1
  obtain ⟨m,a,b⟩ := q.place (x:=i+1) (.inr rfl)
  obtain ⟨m',a',b'⟩ := q.place (x:=i) (.inl rfl)
  have w : m≠m' := by
    intro e;subst m'
    have := b.branchUnique b' f.branch c.good a l (.inr rfl) (.inl rfl)
    omega
  have z : r.flux p m'=0 :=
    (f.value c l q a' (.inl rfl) b').symm.trans (v.quiet (Nat.le_refl _))
  have u : r.flux p m≠0 := by rw [← f.value c l q a (.inr rfl) b]; exact v.nonzero
  refine ⟨m,f,a,?_⟩
  intro j y g s h
  constructor
  · intro live
    obtain ⟨x,d,e⟩ := s.place h
    by_cases r1 : x=m
    · subst x;exact e
    have r2 : x=m' := by unfold limb at a a' d;omega
    subst x
    exact (live ((f.value c g s a' h e).trans z)).elim
  intro e
  rwa [f.value c g s a h e]

theorem flux_span (l : x≤y)
    (q : ∀ i, x≤i → i<y → ¬r.inFan p i) : r.flux p x=r.flux p y := by
  induction y with
  | zero =>
    have : x=0 := by omega
    subst x;rfl
  | succ y ih =>
    by_cases d : x=y+1
    · rw [d]
    rw [flux_step,spoke_off (q y (by omega) (by omega)),Int.add_zero]
    exact ih (by omega) (fun i v w => q i v (by omega))

theorem Fan.around_flux (t : r.Fan p) (c : r.Core) (l : x≤r.len) (b : r.flux p x≠0) :
    ∃ i j, i<x ∧ x≤j ∧ j<r.len ∧ r.inFan p i ∧ r.inFan p j ∧
      ∀ k, i<k → k<j → ¬r.inFan p k := by
  have left : ∃ h, h<x ∧ r.inFan p h := by
    apply Classical.byContradiction
    intro q
    apply b
    rw [← flux_span (Nat.zero_le _) (fun j _ w e => q ⟨j,w,e⟩)]
    rfl
  have right : ∃ h, x≤h ∧ h<r.len ∧ r.inFan p h := by
    apply Classical.byContradiction
    intro q
    apply b
    rw [flux_span l (fun j y w e => q ⟨j,y,w,e⟩),t.zero c]
  obtain ⟨i,u,f,e⟩ := last_before (r.inFan p) left
  obtain ⟨j,⟨v,z,g⟩,w⟩ := pick_first (fun h => x≤h ∧ h<r.len ∧ r.inFan p h) right
  refine ⟨i,j,u,v,z,f,g,?_⟩
  intro k a b d
  by_cases y : k<x
  · have := e k y d;omega
  exact w k b ⟨by omega,by omega,d⟩

#print axioms Fan.outer
end Morgan.Bank.Road
