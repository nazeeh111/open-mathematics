import StackSpacing

namespace Morgan.Stack
open Sweep

variable {X : List Event} {U : Live} {P : Pages} {w : Ranks} {c b a d : Wall}
  {i j : Nat} {C : List Gap} {f : Nat → Nat} {s : Int}

structure Flank (f : Nat → Nat) (b c : Wall) : Prop where
  page : c.page = b.page
  around : c.wrap (b.map f)
  low : Near f b.lo c.lo
  high : Near f b.hi c.hi

theorem Flank.ok (e : Flank f b c) (h : b.ok) (m : Strict f) : c.ok :=
  Nat.lt_trans e.around.1 (Nat.lt_trans (m h) e.around.2)

theorem Flank.separate (e : Flank f b c) (d : a = b ∨ Distinct a b) :
    Distinct (a.map f) c := by
  rcases d with rfl|h
  · exact .inr (.inr (.inr e.around))
  exact scaled_free e.low e.high h

theorem Flank.old (e : Flank f b c) (h : b.clear P) :
    Room (lift f P) b.page c.lo c.hi :=
  Room.near h e.low e.high

theorem flank_pair (m : Space 3 f) (b : Wall) (i j : Nat) :
    ∃ c d, Flank f b c ∧ Flank f b d ∧ (i = j → c = d) ∧ (i ≠ j → c.wrap d) := by
  have start := m.start b.lo
  let c : Wall := ⟨f b.lo - 2, f b.hi + 2,b.page⟩
  let d : Wall := ⟨f b.lo - 1, f b.hi + 1,b.page⟩
  have fc : Flank f b c := by
    refine ⟨rfl,?_,m.near ?_ ?_,m.near ?_ ?_⟩
    all_goals simp only [c,Wall.map,Wall.wrap]; omega
  have fd : Flank f b d := by
    refine ⟨rfl,?_,m.near ?_ ?_,m.near ?_ ?_⟩
    all_goals simp only [d,Wall.map,Wall.wrap]; omega
  by_cases e : i = j
  · exact ⟨c,c,fc,fc,fun _ => rfl,fun z => False.elim (z e)⟩
  exact ⟨c,d,fc,fd,fun z => False.elim (e z),by intro; simp only [c,d,Wall.wrap]; omega⟩

structure BayPair (f : Nat → Nat) (b c d : Wall) : Prop where
  outer : Flank f b c
  inner : Flank f b d
  ok : b.ok
  low : c.lo ≤ d.lo
  high : d.hi ≤ c.hi
  inc : Strict f

def ties (b c d : Wall) := link (!b.page) c d

theorem BayPair.install (h : BayPair f b c d) (k : Plane P) :
    Plane (union (lift f P) (ties b c d)) := by
  have old : Plane (lift f P) := by
    rintro _ _ _ _ _ ⟨i,j,u,rfl,rfl⟩ ⟨x,y,v,rfl,rfl⟩
    simpa only [Arches.Apart,Arches.inside,Strict.lt h.inc] using k u v
  intro p x y i j m n
  refine Plane.add (P := lift f P) (Q := ties b c d) old
    (plane_link (p := !b.page) h.low h.high (h.inner.ok h.ok h.inc)) ?_ m n
  rintro _ _ _ ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact Room.window (p := !b.page) h.outer.low h.inner.low (.inr ⟨h.outer.around.1,h.inner.around.1⟩)
  · exact Room.window (p := !b.page) h.outer.high h.inner.high (.inl ⟨h.outer.around.2,h.inner.around.2⟩)

theorem BayPair.safe (h : BayPair f b c d) (z) : beyond c d (f z) := by
  by_cases l : z < b.lo
  · exact .inl (h.outer.low.low z l)
  by_cases r : b.hi < z
  · exact .inr (.inl (h.outer.high.high z r))
  have v : f b.lo ≤ f z := by
    by_cases e : z = b.lo
    · subst z; omega
    exact Nat.le_of_lt (h.inc (by omega))
  have u : f z ≤ f b.hi := by
    by_cases e : z = b.hi
    · subst z; omega
    exact Nat.le_of_lt (h.inc (by omega))
  exact .inr (.inr ⟨Nat.lt_of_lt_of_le h.inner.around.1 v,
    Nat.lt_of_le_of_lt u h.inner.around.2⟩)

theorem BayPair.keepRoom (h : BayPair f b c d) {p x y} (v : Room P p x y) :
    Room (union (lift f P) (ties b c d)) p (f x) (f y) :=
  Room.add (Q := ties b c d) (Room.map v h.inc)
    (link_far (p := !b.page) (q := p) h.low h.high (h.inner.ok h.ok h.inc)
      (h.safe _) (h.safe _))

theorem untouched {x y} (v : Room (lift f P) b.page x y) :
    Room (union (lift f P) (ties b c d)) b.page x y := by
  refine Room.add (Q := ties b c d) v ?_
  rintro _ _ ⟨e,_⟩
  cases h : b.page <;> simp [h] at e

theorem BayPair.keepView (h : BayPair f b c d) (v : View U w P C) :
    View U (fun i => (w i).map f) (union (lift f P) (ties b c d)) C := by
  intro g m
  have vg := v g m
  refine ⟨fun k => ⟨(vg.above k).1,h.keepRoom (vg.above k).2⟩,
    fun k => ⟨(vg.below k).1,h.keepRoom (vg.below k).2⟩,?_⟩
  intro u l
  apply Door.rebase (b' := (w g.dn).map f) (vg.conn u l) h.inc ⟨fun _ e => h.inc e,fun _ e => h.inc e⟩ rfl
  · exact fun _ _ e => h.keepRoom e
  exact fun _ _ _ _ _ e => h.keepRoom e

theorem BayPair.openDoor (h : BayPair f b c d) (pr : Door P a b s) :
    Door (union (lift f P) (ties b c d)) (a.map f) c s := by
  apply Door.rebase pr h.inc ⟨h.outer.low.low,h.outer.high.high⟩ h.outer.page
  · intro z _ e
    exact untouched (Room.near e h.outer.low (Strict.near h.inc z))
  exact fun _ _ _ _ _ e => h.keepRoom e

end Morgan.Stack
