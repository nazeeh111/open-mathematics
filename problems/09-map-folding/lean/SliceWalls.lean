import MovedVisits
import ShiftLinks

/-! On the gate page, fixed links cannot tell apart the stationary
targets of a closed extreme slice. This handles links around the boundary
of a band as well as links lying entirely inside or outside. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}

variable {M P : SetN} {K n o u v : Nat} {w' : Order} {r z' : Bool}

theorem wall_inner (e : encl q.w i j) (t : Bool) :
    low q.w i < q.w j t ∧ q.w j t < high q.w i := by
  have := wall_bounds q.w j t
  unfold encl at e;omega

theorem above.outer (u : q.above x i) (a : sep q.w (q.h x) (q.out x)) :
    encl q.w (q.out x) (q.out i) := by
  have d := u.top.edge
  rw [u.page] at d
  exact q.ok.mate_ray d u.bot.edge a u.ins
    (fun e => u.bot.out (q.band.down d.left u.bot.edge.right u.top.inn e))

theorem wall_same (a : q.gate i) (b : q.gate j) (d : q.gate k) (s t r : Bool) :
    q.w (q.out k) r < q.w (q.h i) s ↔ q.w (q.out k) r < q.w (q.h j) t := by
  have e := q.band.below q.ok a.edge.left b.edge.left d.edge.right a.inn b.inn d.out s t r
  have f := q.ok.ne (s:=s) (t:=r) a.edge.left d.edge.right
    (.inl fun z => d.out (z ▸ a.inn))
  have g := q.ok.ne (s:=t) (t:=r) b.edge.left d.edge.right
    (.inl fun z => d.out (z ▸ b.inn))
  unfold Zone.h Zone.out;omega

theorem Slice.side_eq (f : q.Slice x s P) (a : P i) (b : P j)
    (d : q.gate k) (m : x%2=k%2) (y : ¬P k) (t r z' : Bool) :
    q.w (q.h k) z' < q.w (q.h i) t ↔ q.w (q.h k) z' < q.w (q.h j) r := by
  by_cases v : q.above x k
  · have w := f.side _ _ a v y
    have g := f.side _ _ b v y
    have := wall_bounds q.w (q.h i) t
    have := wall_bounds q.w (q.h j) r
    have := wall_bounds q.w (q.h k) z'
    cases s <;> simp only [flank,precedes,below,if_true,if_false,Bool.false_eq_true] at w g <;> omega
  have u := f.strict a
  have w1 := wall_inner u.ins t
  have w2 := wall_inner (f.strict b).ins r
  have l : ¬under q.w (q.h x) (q.w (q.h k) z') := fun z =>
    v ⟨u.top,d,m,(q.ok.inside u.top.edge.left d.edge.left z').mp z⟩
  unfold under at l
  rw [mid.bounds] at l
  change ¬(low q.w (q.h x)<q.w (q.h k) z' ∧ q.w (q.h k) z'<high q.w (q.h x)) at l
  omega

theorem Block.fixed_test (m : q.Block P M) (sl : q.Slice x s P)
    (a : P i) (b : P j) (d : Edge q.n (x%2) k l)
    (u : ¬M k) (v : ¬q.B l) (t r z' : Bool) :
    q.w k z' < q.w (q.h i) t ↔ q.w k z' < q.w (q.h j) r := by
  by_cases e : q.B k
  · obtain ⟨g,f,_⟩ := d.gate e v
    have n : ¬P (edge k l) := by
      intro y
      have c := m.here y
      unfold Zone.h at c; rw [f] at c;exact u c
    have c := sl.side_eq a b g d.page n t r z'
    unfold Zone.h at c ⊢
    rwa [f] at c
  have p := (m.gate a).edge.left
  have z := (m.gate b).edge.left
  have y := q.band.outside p z d.left (m.gate a).inn (m.gate b).inn e t r z'
  have t1 := q.ok.ne (s:=t) (t:=z') p d.left (.inl (fun o => e (o ▸ (m.gate a).inn)))
  have t2 := q.ok.ne (s:=r) (t:=z') z d.left (.inl (fun o => e (o ▸ (m.gate b).inn)))
  unfold mid at y
  unfold Zone.h;omega

theorem Block.no_touch (m : q.Block P M) (a : P i) (d : Edge q.n (i%2) k l)
    (u : ¬M k) (v : ¬M l) : k ≠ q.out i ∧ l≠q.out i := by
  have z := (m.gate a).edge
  have n := z.away d (fun t => u (t ▸ m.here a)) (fun t => v (t ▸ m.here a))
  have t := z.distinct d n
  exact ⟨Ne.symm t.2.2.1,Ne.symm t.2.2.2⟩

theorem Block.avoid (m : q.Block P M) (a : P i) (d : Edge q.n (i%2) k l)
    (u : ¬M k) (v : ¬M l) (r t : Bool) :
    mid (q.w k r) (q.w l r) (q.w (q.out i) t) ↔
      mid (q.w k r) (q.w l r) (q.w (q.h i) t) := by
  have z := (m.gate a).edge
  have n := z.away d (fun t => u (t ▸ m.here a)) (fun t => v (t ▸ m.here a))
  exact (q.ok.parallel d z (.inl (Ne.symm n))).rev₂

theorem Block.targets (m : q.Block P M) (sl : q.Slice x s P)
    (a : P i) (b : P j) (d : Edge q.n (x%2) k l)
    (u : ¬M k) (v : ¬M l) (t r z' : Bool) :
    mid (q.w k z') (q.w l z') (q.w (q.out i) t) ↔
    mid (q.w k z') (q.w l z') (q.w (q.out j) r) := by
  by_cases c : q.B k ∧ q.B l
  · exact iff_of_false
      (q.band.outside d.left d.right (m.gate a).edge.right c.1 c.2 (m.gate a).out z' z' t)
      (q.band.outside d.left d.right (m.gate b).edge.right c.1 c.2 (m.gate b).out z' z' r)
  have e1 := d
  have e2 := d
  rw [(sl.strict a).page] at e1
  rw [(sl.strict b).page] at e2
  rw [m.avoid a e1 u v,m.avoid b e2 u v]
  have eq (i : Nat) (a : P i) (t : Bool) :
      mid (q.w k z') (q.w l z') (q.w (q.h i) t) ↔
      ¬(q.w k z'<q.w (q.h i) t ↔ q.w l z'<q.w (q.h i) t) :=
    mid.cut (q.ok.ne d.left (m.gate a).edge.left (.inl fun y => u (y.symm ▸ m.here a)))
      (q.ok.ne d.right (m.gate a).edge.left (.inl fun y => v (y.symm ▸ m.here a)))
  have ck {k l : Nat} (d : Edge q.n (x%2) k l) (u : ¬M k) (c : ¬(q.B k ∧ q.B l)) :
      q.w k z'<q.w (q.h i) t ↔ q.w k z'<q.w (q.h j) r := by
    by_cases z : q.B l
    · have w : ¬ q.B k := fun f => c ⟨f,z⟩
      have y := q.band.outside (m.gate a).edge.left (m.gate b).edge.left d.left
        (m.gate a).inn (m.gate b).inn w t r z'
      have s1 := q.ok.ne (s:=t) (t:=z') (m.gate a).edge.left d.left
        (.inl fun o => w (o ▸ (m.gate a).inn))
      have s2 := q.ok.ne (s:=r) (t:=z') (m.gate b).edge.left d.left
        (.inl fun o => w (o ▸ (m.gate b).inn))
      unfold mid at y
      unfold Zone.h;omega
    exact m.fixed_test sl a b d u z t r z'
  rw [eq _ a,eq _ b,ck d u c,ck d.rev v (fun g => c g.symm)]

#print axioms Block.targets

end Zone
end

end Ribbon
