import NewSplit

/-! Moving a closed slice of gates into the opposite arm loses its
splits across the parent. No new split appears anywhere. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}

variable {M P : SetN} {K n o u v : Nat} {w' : Order} {r z' : Bool}

theorem Block.remove (m : q.Block P M) (f : q.Slice x s P)
    (z : sep q.w (q.h x) (q.out x)) (w : q.TargetSlot P K)
    (u : Place q.n q.w M K w') (g : Legal q.n w') (i0 : P i) :
    ¬ folded w' x i := by
  have h := f.strict i0
  have d := h.bot.edge
  rw [← h.page] at d
  have p := h.top.edge.split_iff (w:=w') d
  rw [h.top.idx,h.bot.idx] at p
  have a := m.station f h.top
  have b := m.there h.bot
  have l := h.top.edge.left
  have t := h.outer z
  have side : ¬encl w' (q.h x) (q.out i) := fun e =>
    z.rev.exc t ((u.same q.ok g l d.right (iff_of_false a b)).mp e)
  have front : ¬encl w' (q.h x) (q.h i) := by
    intro v
    have st := (u.encl g l d.left a (m.here i0)).mp v
    obtain ⟨k,y,r⟩ := w
    exact z.rev.exc ((f.strict y).outer z)
      (at_flank r l (m.gate y).edge.right st)
  exact fun e => (p.mp e.2).elim (fun v => front v.1) (fun v => side v.1)

theorem above.was (d : q.above x i) (z : sep q.w (q.h x) (q.out x)) :
    folded q.w x i := by
  have e := d.top.edge
  have h := d.bot.edge
  rw [← d.page] at h
  have a := e.ray.mpr z
  have b := (e.split_iff h).mpr (Or.inl ⟨d.ins,d.outer z⟩)
  rw [d.top.idx] at a b
  rw [d.bot.idx] at b
  exact ⟨a,b⟩

theorem escapeRay (opt : Best q.n q.w) (z : sep q.w (q.h x) (q.out x)) :
    q.Escapes x := by
  intro s P f
  apply Classical.byContradiction
  intro a
  have m := lift_closed (P:=P) (q:=q) (fun i p => (f.strict p).bot) a
  obtain ⟨i,h⟩ := f.exists1
  obtain ⟨K,w,d⟩ := RaySlot m f z
  obtain ⟨v,u⟩ := q.ok.place (q.selected P) K
  have g := d.legal q.ok u
  have b := d.same q.ok u
  have x1 := f.strict h
  exact opt.rays g b (m.noSplits f z w u g b) x1.top.lt x1.bot.lt (x1.was z) (m.remove f z w u g h)

theorem rayEvent (opt : Best q.n q.w) (g : q.gate x)
    (z : sep q.w (q.h x) (q.out x)) (h : q.branch x) :
    Cut.Two.ActiveBranch q x :=
  event_of_escape g h (escapeRay opt z)

theorem allCrossings {t : Cut.Two} (a : t.clearOutside) (opt : Best t.n t.w)
    (g : t.cross x) : Cut.Two.Linear t.n t.w x :=
  Cut.Two.chain_of_events a (fun b _ u h =>
    rayEvent (q:=t.zone b) opt (Cut.Two.gate u b) (Cut.Two.arms u b) h) g

#print axioms allCrossings

end Zone
end

end Ribbon
