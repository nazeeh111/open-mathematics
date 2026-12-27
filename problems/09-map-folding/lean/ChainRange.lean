import EndReturn

/-! Follow a single aligned arm through an arbitrary chain of
descendants. At a cut between two leaves, a nonzero coordinate
requires a visit to that interval by a positive intermediate step. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p q m x y u : Nat}

def MarkBetween (r : Road) (e p i j : Nat) :=
  ∃ k, i<k ∧ k<j ∧ r.straight k ∧ r.dir k=true ∧ r.transit e k ∧ r.transit k p

structure RangeTrace (r : Road) (e p x : Nat) : Prop where
  arm : limb p x
  zero : ∀ i j, r.Tip i → r.Tip j → (p<i ∨ j<p) →
    ¬r.MarkBetween e p i j → r.ClearRange x i j

theorem ClearRange.past (z : r.ClearRange x i j) (c : r.Core)
    (d : r.Door p q x y) (s : r.Tip i) (t : r.Tip j) (l : i≤j)
    (o : p<i ∨ j<p) (w : q<i ∨ j<q) : r.ClearRange y i j := by
  intro k a b f
  have := t.within
  have v := d.differences c k (by omega) f i s.within s.pulse
  have h := d.start
  have g := d.foot
  unfold limb at h g
  simp only [pole,lowerWind,z k a b f,s.zero _ (d.start.bound d.upper),
    s.zero _ (d.foot.bound d.lower)] at v
  (repeat' split at v) <;> omega

theorem Core.avoid (c : r.Core) (s : r.Tip i) (t : r.Tip j)
    (l : q<r.len) (h : r.straight q) (b : r.transit e q)
    (u : p<r.len) (v : r.transit q p) (w : p<i ∨ j<p)
    (no : ¬r.MarkBetween e p i j) : q<i ∨ j<q := by
  apply Classical.byContradiction
  intro a
  have n1 : q≠i := by rintro rfl; exact s.none _ u v
  have n2 : q≠j := by rintro rfl; exact t.none _ u v
  cases d : r.dir q
  · obtain ⟨m,z,g,f⟩ := c.good.first_branch u v
    obtain ⟨m1,m2,m3⟩ := c.inner_child s t (by omega) (by omega) h d z g
    exact no ⟨m,m2,m3,c.good.child l z h g.1.2,m1,b.trans g.1,f.resolve_left (by omega)⟩
  exact no ⟨q,by omega,by omega,h,d,b,v⟩

theorem Core.follow (c : r.Core) (a : r.OuterBranch e) (l : p<r.len)
    (h : r.touch e p) : ∃ x, r.RangeTrace e p x := by
  obtain ⟨x,w,z⟩ := a.plain
  have base : r.RangeTrace e e x :=
    ⟨w,fun i j s t o _ => z.away e (w.bound a.within) i j s t o⟩
  suffices ∀ q y, q<r.len → r.straight q → r.touch e q → r.RangeTrace e q y →
      r.touch q p → ∃ m, r.RangeTrace e p m from
    this e x a.within a.pulse (.inl rfl) base h
  intro q y u f b d v
  generalize k0 : r.spanSize q=n
  induction n using Nat.strongRecOn generalizing q y with
  | ind n ih =>
    rcases v with eq|v
    · subst q;exact ⟨y,d⟩
    obtain ⟨k,m,j1,j2⟩ := c.good.first_branch l v
    obtain ⟨r1,r2,r3⟩ := j1.1.both d.arm
    have door : r.Door q k y r1 := ⟨u,m,f,j1,d.arm,r2,r3⟩
    have eq1 : r.transit e k := by
      rcases b with rfl|b
      · exact j1.1
      exact b.trans j1.1
    have := c.good.smaller_span m j1.1
    refine ih _ (by omega : r.spanSize k<n) (q:=k) (y:=r1) m
      (c.good.child u m f j1.1.2) (.inr eq1) ⟨r2,?_⟩ j2 rfl
    intro i j s t o no
    have out : q<i ∨ j<q := by
      rcases b with eq|b
      · subst q;exact a.outside i j s t
      exact c.avoid s t u f b m j1.1 o no
    have z1 : ¬r.MarkBetween e q i j := by
      rintro ⟨g,v1,v2,v3,v4,v5,v6⟩
      exact no ⟨g,v1,v2,v3,v4,v5,v6.trans j1.1⟩
    intro k1 l1 l2 g1
    exact (d.zero i j s t out z1).past c door s t (by omega) out o k1 l1 l2 g1

#print axioms Core.follow

end Morgan.Bank.Road
