import OneArm

/-! A lowest branching step distinguishes the same arm every time
one of its children occurs. Its cut coordinate starts and ends at
zero, and on a visit to this arm it is nonzero. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y u v : Nat}

def jump (r : Road) (p i : Nat) := (p=i ∧ r.dir p=true) ∨ r.transit p i

theorem jump.hit (h : r.jump p i) : r.touch p i := h.imp_left And.left

theorem Twig.change (t : r.Twig p) (c : r.Core) :
    r.wind (i+1) p≠r.wind i p ↔ r.jump p i := by
  have q := c.active.weighted_change t.within t.pulse i
  have d := nonzero_weight r i
  by_cases a : r.transit p i
  · rw [subtree_on (.inr a),signal_on a] at q
    refine ⟨fun _ => .inr a,fun _ u => ?_⟩
    rw [u,Int.sub_self,Int.mul_zero] at q
    split at q <;> omega
  by_cases b : p=i
  · subst i
    rw [subtree_on (.inl rfl),signal_off a] at q
    cases h : r.dir p
    · have m : r.wind (p+1) p=r.wind p p := by
        rw [if_neg (by simp [h]),Int.neg_zero] at q
        have z := (Int.mul_eq_zero.mp q).resolve_left d
        omega
      simp [jump,a,h,m]
    rw [if_pos h] at q
    refine ⟨fun _ => .inl ⟨rfl,h⟩,fun _ u => ?_⟩
    rw [u,Int.sub_self,Int.mul_zero] at q
    exact d q.symm
  rw [subtree_off (fun d => a (d.resolve_left b)),signal_off a,Int.neg_zero,ite_self] at q
  have z := (Int.mul_eq_zero.mp q).resolve_left (nonzero_weight r p)
  have e : r.wind (i+1) p=r.wind i p := by omega
  simp [jump,b,a,e]

theorem jump.slot_of (f : r.jump p i) (h : limb i x) :
    ∃ m, limb p m ∧ r.slot p m i x := by
  rcases f with ⟨rfl,_⟩|v
  · exact ⟨x,h,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨m,a,u⟩ := v.covered h
  exact ⟨m,a,.inr ⟨v,u⟩⟩

theorem Twig.same_arm (t : r.Twig p) (c : r.Core) (a : limb p m)
    (l : i<r.len) (u : j<r.len) (v : r.jump p i) (w : r.jump p j)
    (h : limb i x) (k : limb j y) (s : r.slot p m i x) (b : r.slot p m j y) :
    r.EqualWind x y := by
  rcases s with ⟨s1,s2⟩|⟨e,e1⟩ <;> rcases b with ⟨b1,b2⟩|⟨d,d1⟩
  · rw [← s2,← b2];exact fun _ _ _ => rfl
  · subst i;subst x
    have z := t.port c u d
    have f : r.Door p j m y := ⟨t.within,u,t.pulse,z.1,a,k,d1⟩
    have pos := (v.resolve_right (no_self _ _)).2
    exact (f.roof c ((a.constant t.pulse).trans pos)
      (z.negative c.good t.within t.pulse u k)).symm
  · subst j;subst y
    have z := t.port c l e
    have f : r.Door p i m x := ⟨t.within,l,t.pulse,z.1,a,h,e1⟩
    have pos := (w.resolve_right (no_self _ _)).2
    exact f.roof c ((a.constant t.pulse).trans pos)
      (z.negative c.good t.within t.pulse l h)
  have z := t.port c l e
  have o := t.port c u d
  have f : r.Door p i m x := ⟨t.within,l,t.pulse,z.1,a,h,e1⟩
  have g : r.Door p j m y := ⟨t.within,u,t.pulse,o.1,a,k,d1⟩
  exact f.shared g c (z.negative c.good t.within t.pulse l h)
    (o.negative c.good t.within t.pulse u k)

structure FarArm (r : Road) (p m : Nat) : Prop extends r.Twig p where
  arm : limb p m
  activeSide : ∀ i x, i<r.len → r.jump p i → limb i x →
      (r.wind x p≠0 ↔ r.slot p m i x)

theorem Twig.still (t : r.Twig p) (c : r.Core) (l : x≤y)
    (q : ∀ i, x≤i → i<y → ¬r.jump p i) : r.wind x p=r.wind y p := by
  induction y with
  | zero =>
    have : x=0 := by omega
    subst x;rfl
  | succ y ih =>
    by_cases d : x=y+1
    · rw [d]
    have b : r.wind (y+1) p = r.wind y p := Classical.byContradiction
      (fun e => q y (by omega) (by omega) ((t.change c).mp e))
    exact (ih (by omega) (fun i v w => q i v (by omega))).trans b.symm

theorem Twig.first_jump (t : r.Twig p) :
    ∃ i, i<r.len ∧ r.jump p i ∧ ∀ j, j<i → ¬r.jump p j := by
  suffices ∀ k, k<r.len → r.jump p k →
      ∃ i, i<r.len ∧ r.jump p i ∧ ∀ j, j<i → ¬r.jump p j by
    obtain ⟨k,l,u⟩ := t.some
    exact this k l (.inr u)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l v
    by_cases d : ∃ j, j<k ∧ r.jump p j
    · obtain ⟨j,u,h⟩ := d
      exact ih _ u (by omega) h
    exact ⟨k,l,v,fun j b e => d ⟨j,b,e⟩⟩

theorem Twig.far (t : r.Twig p) (c : r.Core) : ∃ m, r.FarArm p m := by
  obtain ⟨i,l,v,q⟩ := t.first_jump
  obtain ⟨m,a,b⟩ := v.slot_of (x:=i+1) (.inr rfl)
  obtain ⟨m',a',b'⟩ := v.slot_of (x:=i) (.inl rfl)
  have w : m≠m' := by
    intro e;subst m'
    have := b.unique b' t c.good a l (.inr rfl) (.inl rfl)
    omega
  have z : r.wind i p=0 := (t.still c (Nat.zero_le _) (fun j _ h => q j h)).symm.trans (wind_zero _ _)
  have u : r.wind (i+1) p≠0 := by
    have h := (t.change c).mpr v
    omega
  refine ⟨m,t,a,?_⟩
  intro j y g s h
  constructor
  · intro f
    obtain ⟨x,d,e⟩ := s.slot_of h
    by_cases r1 : x=m
    · subst x;exact e
    have r2 : x=m' := by unfold limb at a a' d;omega
    subst x
    exact (f ((t.same_arm c a' g l s v h (.inl rfl) e b' p t.within t.pulse).trans z)).elim
  intro e
  rwa [t.same_arm c a g l s v h (.inr rfl) e b p t.within t.pulse]

#print axioms Twig.far


end Morgan.Bank.Road
