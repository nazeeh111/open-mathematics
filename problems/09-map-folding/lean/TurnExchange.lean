import InwardGate

/-! Shift complete visits past the corresponding end of U. The strict
containment order only loses pairs, including pairs with outer member U. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}

variable {M P : SetN} {K n o u v : Nat} {w' : Order} {r z' : Bool}

theorem Inward.extreme (d : q.Inward x) (f : q.Slice x s P)
    (a : P i) (r t : Bool) :
    slot (q.w (q.h x) r) (q.w (q.out x) r) (q.outsideSlot x s) ↔
      mid (q.w (q.h x) r) (q.w (q.out x) r) (q.w (q.out i) t) := by
  have u := f.strict a
  have v := d.dist u.bot.edge.right u.bot.out
    (fun z => u.ne (d.unique u.bot u.page z).symm) t
  have p := wall_inner d.inn r
  have w := wall_bounds q.w (q.out x) r
  unfold slot mid outsideSlot
  simp only [Zone.out] at *
  split <;> omega

theorem Inward.chamber (d : q.Inward x) (f : q.Slice x s P) (m : q.Block P M)
    (a : P i) (e : Edge q.n (x%2) k l) (u : ¬M k) (v : ¬M l) (r t : Bool) :
    slot (q.w k r) (q.w l r) (q.outsideSlot x s) ↔
    mid (q.w k r) (q.w l r) (q.w (q.out i) t) := by
  by_cases h : l=q.out x
  · rw [d.adjacent e h,h];exact d.extreme f a r t
  by_cases z : k=q.out x
  · rw [slot.symm,mid.rev,d.adjacent e.rev z,z];exact d.extreme f a r t
  by_cases both : q.B k ∧ q.B l
  · have w := wall_inner ((d.inside _ e.left).mp both.1) r
    have y := wall_inner ((d.inside _ e.right).mp both.2) r
    refine iff_of_false ?_ (q.band.outside e.left e.right (m.gate a).edge.right
      both.1 both.2 (m.gate a).out r r t)
    unfold slot outsideSlot;split <;> omega
  have eq {k l : Nat} (e : Edge q.n (x%2) k l) (u : ¬M k)
      (y : k≠q.out x) (w : l≠q.out x) (c : ¬(q.B k ∧ q.B l)) :
      q.w k r < q.outsideSlot x s ↔ q.w k r < q.w (q.h i) t := by
    by_cases b : q.B k
    · exact d.fixedGate f m a e u b (fun v => c ⟨b,v⟩) w r t
    exact d.fixed e.left b y (m.gate a).edge.left (m.gate a).inn s r t
  have g := e
  rw [(f.strict a).page] at g
  rw [m.avoid a g u v,mid.cut (q.ok.ne e.left (m.gate a).edge.left
      (.inl (fun z => u (z.symm ▸ m.here a))))
    (q.ok.ne e.right (m.gate a).edge.left (.inl (fun z => v (z.symm ▸ m.here a))))]
  unfold slot
  rw [eq e u z h both,eq e.rev v h z (fun b => both b.symm)]

theorem Inward.fewer (d : q.Inward x) (m : q.Block P M)
    (u : Place q.n q.w M (q.outsideSlot x s) w') (g : Legal q.n w') (a : i≤q.n) (b : j≤q.n)
    (v : encl w' i j) : encl q.w i j := by
  by_cases t : M i
  · exact (u.same q.ok g a b (iff_of_true t (u.contained g a b t v))).mp v
  by_cases r : M j
  · have z := (u.encl g a b t r).mp v
    exact (at_flank (q:=q) (K:=q.outsideSlot x s) (by unfold outsideSlot;split <;> simp)
      a d.gate.edge.right z).trans ((d.inside _ b).mp (m.inside r))
  exact (u.same q.ok g a b (iff_of_false t r)).mp v

theorem escapeTurn (opt : Best q.n q.w) (d : q.Inward x) : q.Escapes x := by
  intro s P f
  apply Classical.byContradiction
  intro a
  have m := lift_closed (P:=P) (q:=q) (fun i p => (f.strict p).bot) a
  obtain ⟨i,h⟩ := f.exists1
  have r := m.safe f (K:=q.outsideSlot x s) (fun _ => d.side f)
    (fun _ b _ _ => fun e => d.chamber f m b e)
  obtain ⟨v,u⟩ := q.ok.place (q.selected P) (q.outsideSlot x s)
  have g := r.legal q.ok u
  have l := d.gate.edge.right
  have t := (m.gate h).edge.left
  exact opt.turns q.ok g (r.same q.ok u)
    (fun _ _ => d.fewer m u g) l t ((d.inside _ t).mp (m.gate h).inn)
    (fun p => d.notInside s ((u.encl g l t (m.there d.gate) (m.here h)).mp p))

#print axioms escapeTurn

end Zone
end

end Ribbon
