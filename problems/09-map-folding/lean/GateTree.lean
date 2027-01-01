import Visits

/-! A vertex is a gate or the formal root n. Every nonmaximal
gate has a unique nearest container on its page. -/
namespace Ribbon

noncomputable section
open Classical

structure Zone where
  n : Nat
  w : Order
  B : SetN
  ok : Legal n w
  band : Band n w B

namespace Zone
abbrev gate (q : Zone) := Gate q.n q.B
abbrev visit (q : Zone) := Visit q.n q.B
abbrev pair (q : Zone) := Pair q.n q.B
abbrev h (q : Zone) := home q.B
abbrev out (q : Zone) := away q.B
def above (q : Zone) (x y : Nat) := q.gate x ∧ q.gate y ∧
  x%2=y%2 ∧ encl q.w (q.h x) (q.h y)
def weak (q : Zone) (x y : Nat) := x=y ∨ q.above x y
def vertex (q : Zone) (x : Nat) := x=q.n ∨ q.gate x
def extent (q : Zone) (i : Nat) := high q.w (q.h i) - low q.w (q.h i)

variable {q : Zone} {x y z p i j k l : Nat}

theorem distinct (a : q.gate i) (b : q.gate j) (e : i%2=j%2) (d : i≠j) :
    q.h i≠q.h j := by
  have s := a.edge
  rw [e] at s
  exact (s.distinct b.edge (by rw [a.idx,b.idx];exact d)).1

theorem above.top (u : q.above i j) : q.gate i := u.1
theorem above.bot (u : q.above i j) : q.gate j := u.2.1
theorem above.page (u : q.above i j) : i%2=j%2 := u.2.2.1
theorem above.ins (u : q.above i j) : encl q.w (q.h i) (q.h j) := u.2.2.2
theorem above.ne (u : q.above i j) : i≠j := fun d => u.ins.ne (congrArg q.h d)
theorem above.rev (u : q.above i j) : ¬q.above j i := fun v => u.ins.asymm v.ins
theorem above.trans (u : q.above i j) (v : q.above j k) : q.above i k :=
  ⟨u.top,v.bot,u.page.trans v.page,u.ins.trans v.ins⟩
theorem above.size (u : q.above i j) : q.extent j < q.extent i := by
  have a := u.ins
  have b : low q.w (q.h j)<high q.w (q.h j) := q.ok.order u.bot.edge.left
  unfold extent
  unfold encl at a;omega

theorem above.chain (u : q.above i k) (v : q.above j k) : i=j ∨ q.above i j ∨ q.above j i := by
  by_cases e : i=j
  · exact .inl e
  have t := u.page.trans v.page.symm
  have x := q.ok.chain u.top.edge.left v.top.edge.left u.ins v.ins
  rcases x.resolve_left (distinct u.top v.top t e) with w|w
  · exact .inr (.inl ⟨u.top,v.top,t,w⟩)
  exact .inr (.inr ⟨v.top,u.top,t.symm,w⟩)

theorem above.wk (u : q.above i j) : q.weak i j := .inr u
theorem weak.trans (u : q.weak i j) (v : q.weak j k) : q.weak i k := by
  rcases u with rfl|u
  · exact v
  rcases v with rfl|v
  · exact u.wk
  exact (u.trans v).wk
theorem above.through (u : q.above i j) (v : q.weak j k) : q.above i k := by
  rcases v with rfl|v
  · exact u
  exact u.trans v
theorem weak.through (u : q.weak i j) (v : q.above j k) : q.above i k := by
  rcases u with rfl|u
  · exact v
  exact u.trans v
theorem weak.chain (u : q.weak i k) (v : q.weak j k) : q.weak i j ∨ q.weak j i := by
  rcases u with rfl|u
  · exact .inr v
  rcases v with rfl|v
  · exact .inl u.wk
  rcases u.chain v with a|a|a
  · exact .inl (.inl a)
  · exact .inl a.wk
  exact .inr a.wk

theorem noRoot (q : Zone) : ¬q.gate q.n := fun e => Nat.lt_irrefl _ e.lt
theorem rootAbove (q : Zone) (j : Nat) : ¬q.above q.n j := fun e => q.noRoot e.top

def parent (q : Zone) (i : Nat) :=
  if h : ∃ j, q.above j i then (minBy q.extent h).choose else q.n

theorem parentSpec (u : q.above j i) : q.above (q.parent i) i ∧ q.weak j (q.parent i) := by
  have e : ∃ k, q.above k i := ⟨j,u⟩
  rw [parent,dif_pos e]
  obtain ⟨v,m⟩ := (minBy q.extent e).choose_spec
  refine ⟨v,?_⟩
  rcases u.chain v with d|d|d
  · exact .inl d
  · exact d.wk
  exact False.elim (Nat.not_lt_of_le (m j u) d.size)

def child (q : Zone) (x i : Nat) := q.gate i ∧ q.parent i=x
def branch (q : Zone) (x : Nat) := ∃ i j, q.child x i ∧ q.child x j ∧ i≠j

theorem toParent (g : q.gate i) : q.child (q.parent i) i := ⟨g,rfl⟩

theorem parentSpec' (q : Zone) (i : Nat) :
    q.parent i=q.n ∨ q.above (q.parent i) i := by
  by_cases h : ∃ j, q.above j i
  · obtain ⟨j,e⟩ := h;exact .inr (parentSpec e).1
  rw [parent,dif_neg h];exact .inl rfl

theorem child.narrow (c : q.child x i) (a : x≠q.n) : q.above x i := by
  rw [← c.2]
  exact (q.parentSpec' i).resolve_left (fun d => a (c.2.symm.trans d))

theorem child.edge (c : q.child x i) (a : q.gate x) : q.above x i :=
  c.narrow (Nat.ne_of_lt a.lt)

theorem child.vert (c : q.child x i) : q.vertex x := by
  by_cases h : x=q.n
  · exact .inl h
  exact .inr (c.narrow h).top

theorem child.upper (c : q.child x i) (u : q.above j i) : q.weak j x := by
  rw [← c.2];exact (parentSpec u).2

theorem child.sib (a : q.child x i) (b : q.child x j) : ¬q.above i j := by
  intro u
  have t := b.upper u
  have e : x≠q.n := by
    intro eq
    rw [eq] at t
    rcases t with rfl|t
    · exact q.noRoot u.top
    exact q.noRoot t.bot
  exact (t.through (a.narrow e)).ne rfl

theorem child.only (a : q.child x i) (b : q.child x j)
    (u : q.weak i z) (v : q.weak j z) : i=j := by
  rcases u.chain v with (e|e)|(e|e)
  · exact e
  · exact False.elim (a.sib b e)
  · exact e.symm
  exact False.elim (b.sib a e)

theorem child_exists (g : q.gate j) (u : x=q.n ∨ q.above x j) :
    ∃ i, q.child x i ∧ q.weak i j := by
  let P := fun i => q.gate i ∧ q.weak i j ∧ (x=q.n ∨ q.above x i)
  have bd : ∃ m, ∀ i, i<q.n → q.extent i ≤ m := by
    generalize q.n=k
    induction k with
    | zero => exact ⟨0,by intros;omega⟩
    | succ k ih =>
      obtain ⟨m,h⟩ := ih
      exact ⟨max m (q.extent k),fun i l => by
        by_cases e : i=k
        · subst i;omega
        have := h i (by omega);omega⟩
  obtain ⟨m,t⟩ := bd
  obtain ⟨i,⟨a,b,c⟩,d⟩ := maxBy (P:=P) q.extent (n:=m)
    (fun i h => t i h.1.lt) ⟨j,g,.inl rfl,u⟩
  refine ⟨i,⟨a,?_⟩,b⟩
  by_cases s : q.parent i=x
  · exact s
  have k : q.above (q.parent i) i := by
    rcases c with e|e
    · exact (q.parentSpec' i).resolve_left (fun l => s (l.trans e.symm))
    exact (parentSpec e).1
  have r : x=q.n ∨ q.above x (q.parent i) := c.imp_right fun e =>
    ((parentSpec e).2 : x=q.parent i ∨ _).resolve_left (Ne.symm s)
  exact False.elim (Nat.not_lt_of_le (d _ ⟨k.top,(k.through b).wk,r⟩) k.size)

end Zone
end

end Ribbon
