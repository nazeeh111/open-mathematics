import NearestTips

/-! Find two geographically consecutive leaves by finite descent.
The interval between their representatives can contain no wall of a
competing straight step on the same page. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y : Nat}

theorem between_wall {u v : Nat} (l : x<y)
    (r1 : x≠u) (r2 : x≠v) (r3 : y≠u) (r4 : y≠v)
    (e : ¬Apart u v x y) : x<u ∧ u<y ∨ x<v ∧ v<y := by
  unfold Apart inside at e
  omega

theorem freePair.back (d : r.freePair i j) (q : i%2=j%2) : r.freePair j i :=
  fun k t w x y b => (d k t (w.trans q.symm) y x b).symm

theorem Twig.closer (t : r.Twig p) (g : r.Good)
    (l : i<r.len) (u : j<r.len) (v : r.transit p i) (w : r.transit p j)
    (a : r.site p i x) (b : r.site p j y) (m : x<y)
    (d : ¬r.freePair i j) : ∃ k z, k<r.len ∧ r.transit p k ∧ k≠i ∧
        k≠j ∧ r.site p k z ∧ x<z ∧ z<y := by
  apply Classical.byContradiction
  intro f
  apply d
  intro k o q e h r0
  apply Classical.byContradiction
  intro c
  have q1 := v.1.trans q.symm
  have q2 := w.1.symm.trans q1
  have y0 := t.site_pair g v w l u k o q1 e h r0 c
  have aa := a
  have bb := b
  obtain ⟨i1,t1,_,a1,rfl⟩ := aa
  obtain ⟨j1,t2,_,a2,rfl⟩ := bb
  have e1 := (t.leaves _ l v).test g o q.symm e t1 r0 a1
  have e2 := (t.leaves _ u w).test g o q2 h t2 r0 a2
  have v1 := t1.disjoint (b:=k) (.inl rfl) q.symm (Ne.symm e)
  have v2 := t1.disjoint (b:=k+1) (.inr rfl) q.symm (Ne.symm e)
  have w1 := t2.disjoint (b:=k) (.inl rfl) q2 (Ne.symm h)
  have w2 := t2.disjoint (b:=k+1) (.inr rfl) q2 (Ne.symm h)
  have x1 : ¬Apart (r.wall k r0) (r.wall (k+1) r0) (r.wall i1 a1) (r.wall j1 a2) :=
    fun z => c (e1.trans (z.trans e2.symm))
  rcases between_wall m (g.ne (t1.bound l) (Nat.le_of_lt o) (.inl v1))
      (g.ne (t1.bound l) o (.inl v2)) (g.ne (t2.bound u) (Nat.le_of_lt o) (.inl w1))
      (g.ne (t2.bound u) o (.inl w2)) x1 with r1|r1
  · exact f ⟨k,_,o,y0,e,h,site.obstacle a b t g o q1 (.inl rfl) r0 r1 y0,r1⟩
  exact f ⟨k,_,o,y0,e,h,site.obstacle a b t g o q1 (.inr rfl) r0 r1 y0,r1⟩

theorem Twig.adjacent (t : r.Twig p) (g : r.Good) (l : i<r.len) (u : j<r.len)
    (v : r.transit p i) (w : r.transit p j) (d : i≠j) :
    ∃ x y, x<y ∧ x<r.len ∧ y<r.len ∧ r.transit p x ∧ r.transit p y ∧ r.freePair x y := by
  suffices ∀ i j x y, i<r.len → j<r.len → r.transit p i → r.transit p j →
      i≠j → r.site p i x → r.site p j y → x<y →
      ∃ z, z<r.len ∧ r.transit p z ∧ z≠i ∧ r.freePair i z by
    obtain ⟨x,b⟩ := v.place
    obtain ⟨y,c⟩ := w.place
    have q := v.1.symm.trans w.1
    have h := b.ne c g l u q d
    rcases Nat.lt_or_gt_of_ne h with r1|r1
    · obtain ⟨z,z1,z2,z3,z4⟩ := this _ _ _ _ l u v w d b c r1
      rcases Nat.lt_or_gt_of_ne z3 with h1|h1
      · exact ⟨z,i,h1,z1,l,z2,v,z4.back (v.1.symm.trans z2.1)⟩
      exact ⟨i,z,h1,l,z1,v,z2,z4⟩
    obtain ⟨z,z1,z2,z3,z4⟩ := this _ _ _ _ u l w v (Ne.symm d) c b r1
    rcases Nat.lt_or_gt_of_ne z3 with h1|h1
    · exact ⟨z,j,h1,z1,u,z2,w,z4.back (w.1.symm.trans z2.1)⟩
    exact ⟨j,z,h1,u,z1,w,z2,z4⟩
  intro i j x y
  induction y using Nat.strongRecOn generalizing j with
  | ind y ih =>
    intro h h1 f f1 e a b c
    by_cases q : r.freePair i j
    · exact ⟨j,h1,f1,Ne.symm e,q⟩
    obtain ⟨k,z,r1,r2,r3,_,z1,z2,z3⟩ := t.closer g h h1 f f1 a b c q
    exact ih z z3 k h r1 f r2 (Ne.symm r3) a z1 z2

#print axioms Twig.adjacent

end Morgan.Bank.Road
