import RayExchange

/-! On a turn from U into its strict interior, every other exit on that
page is a strict descendant. The slot just outside either flank preserves
all comparisons with walls exterior to U. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}

variable {M P : SetN} {K n o u v : Nat} {w' : Order} {r z' : Bool}

structure Inward (q : Zone) (x : Nat) : Prop where
  gate : q.gate x
  inside : ∀ i, i≤q.n → (q.B i ↔ encl q.w (q.out x) i)

def outsideSlot (q : Zone) (x : Nat) (s : Bool) :=
  if s then low q.w (q.out x) else high q.w (q.out x)+1

theorem Inward.inn (d : q.Inward x) : encl q.w (q.out x) (q.h x) :=
  (d.inside _ d.gate.edge.left).mp d.gate.inn

theorem Inward.unique (d : q.Inward x) (g : q.gate i) (p : x%2=i%2) (u : q.out i=q.out x) :
    i=x := by
  have h : Edge q.n (i%2) (q.out x) (q.h i) := by rw [← u];exact g.edge.rev
  rw [← p] at h
  have t : q.h i=q.h x := h.one d.gate.edge.rev
  have s : edge (q.h i) (q.out i) = edge (q.h x) (q.out x) := by rw [u,t]
  rw [show edge (q.h i) (q.out i)=i from g.idx,show edge (q.h x) (q.out x)=x from d.gate.idx] at s
  exact s

theorem Inward.dominates (d : q.Inward x) (g : q.gate i) (p : x%2=i%2) : q.weak x i := by
  by_cases z : x=i
  · exact .inl z
  have e := d.gate.edge.rev
  rw [p] at e
  have a := (d.inside _ g.edge.left).mp g.inn
  have b := mt (d.inside _ g.edge.right).mpr g.out
  have w := q.ok.mate_in e g.edge d.inn a b
  exact .inr ⟨d.gate,g,p,w.resolve_right (distinct d.gate g p z)⟩

theorem Inward.dist (d : q.Inward x) (k0 : k≤q.n) (a : ¬q.B k) (z : k≠q.out x) (r : Bool) :
    q.w k r < low q.w (q.out x) ∨ high q.w (q.out x) < q.w k r := by
  have h := q.ok.ne (s:=r) (t:=false) k0 d.gate.edge.right (.inl z)
  have t := q.ok.ne (s:=r) (t:=true) k0 d.gate.edge.right (.inl z)
  have w : ¬under q.w (q.out x) (q.w k r) := fun g => a ((d.inside _ k0).mpr
    ((q.ok.inside d.gate.edge.right k0 r).mp g))
  unfold under mid at w
  unfold low high
  simp only [Zone.out] at *
  omega

theorem Inward.fixed (d : q.Inward x) (k0 : k≤q.n) (a : ¬q.B k) (z : k≠q.out x)
    (i0 : i≤q.n) (b : q.B i) (s r t : Bool) :
    q.w k r < q.outsideSlot x s ↔ q.w k r < q.w i t := by
  have e := d.dist k0 a z r
  have h := wall_inner ((d.inside _ i0).mp b) t
  unfold outsideSlot;split <;> omega

theorem Inward.side (d : q.Inward x) (f : q.Slice x s P) (a : P i) (r t : Bool) :
    q.w (q.out i) r < q.outsideSlot x s ↔ q.w (q.out i) r < q.w (q.h i) t := by
  have u := f.strict a
  exact d.fixed u.bot.edge.right u.bot.out
    (fun z => u.ne (d.unique u.bot u.page z).symm) u.bot.edge.left u.bot.inn s r t

theorem Inward.fixedGate (d : q.Inward x) (f : q.Slice x s P) (m : q.Block P M)
    (a : P i) (e : Edge q.n (x%2) k l) (u : ¬M k)
    (b : q.B k) (c : ¬q.B l) (y : l≠q.out x) (r t : Bool) :
    q.w k r < q.outsideSlot x s ↔ q.w k r < q.w (q.h i) t := by
  obtain ⟨g,h,w⟩ := e.gate b c
  have ng : ¬P (edge k l) := by
    intro v
    have j := m.here v
    unfold Zone.h at j;rw [h] at j
    exact u j
  have ne : x≠edge k l := fun z => y (w.symm.trans (congrArg q.out z.symm))
  have l0 := (d.dominates g e.page).resolve_left ne
  have v := f.side i _ a l0 ng
  have j1 := wall_inner ((d.inside _ e.left).mp b) r
  have j2 := wall_bounds q.w (q.h i) t
  have j3 := wall_bounds q.w k r
  change q.h (edge k l)=k at h
  cases s <;> simp only [outsideSlot,flank,precedes,below,if_true,if_false,
    Bool.false_eq_true,h] at v ⊢ <;> omega

theorem Inward.adjacent (d : q.Inward x) (e : Edge q.n (x%2) k l)
    (y : l=q.out x) : k=q.h x := by
  rw [y] at e
  exact e.rev.one d.gate.edge.rev

theorem Inward.notInside (_d : q.Inward x) (s : Bool) : ¬inSlot q.w (q.out x) (q.outsideSlot x s) := by
  unfold inSlot
  rw [slot.range]
  change ¬(low q.w (q.out x)<_ ∧ _≤ high q.w (q.out x))
  unfold outsideSlot;split <;> omega

end Zone
end

end Ribbon
