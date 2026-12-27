import BoundaryAlignment
import EdgeLengths

/-! Vertical ordering and positive multiplicity for the cuts in a disk. -/
namespace Morgan.Disk
open Arches LineOrder

structure Outline where
  n : Nat
  col : Nat → Nat
  pos : Nat → Bool
  atom : Nat → Nat
  level : Nat → Int
  u : Nat → Nat
  v : Nat → Nat

def Outline.size (o : Outline) := 2*o.n+1
def Outline.real (o : Outline) (i : Nat) := 0 < i ∧ i ≤ o.n

structure Slots (o : Outline) : Prop where
  zero : o.u 0 = 0 ∧ o.v 0 = 1
  colMax : ∀ {x}, x ≤ o.size → o.col x ≤ o.n
  upper : ∀ {i}, i ≤ o.n → o.u i ≤ o.size ∧ o.col (o.u i) = i ∧ o.pos (o.u i) = true
  lower : ∀ {i}, i ≤ o.n → o.v i ≤ o.size ∧ o.col (o.v i) = i ∧ o.pos (o.v i) = false
  top : ∀ {x}, x ≤ o.size → o.pos x = true → x = o.u (o.col x)
  bot : ∀ {x}, x ≤ o.size → o.pos x = false → x = o.v (o.col x)
  mirror : ∀ {i j}, o.real i → o.real j → i ≠ j →
    Apart (o.u i) (o.v i) (o.u j) (o.v j)
  turns : ∀ {i}, o.real i → rise o.level (o.u i) (o.v i) (-1)

structure Cut where
  a : Nat
  b : Nat
deriving DecidableEq, Repr

def Cut.top (c : Cut) (o : Outline) := if o.pos c.a then c.a else c.b
def Cut.bot (c : Cut) (o : Outline) := if o.pos c.a then c.b else c.a
def source (o : Outline) (c : Cut) := o.col (c.top o)
def target (o : Outline) (c : Cut) := o.col (c.bot o)
def fits (l r : Nat) (c : Cut) := l ≤ c.a ∧ c.b ≤ r
def apart (c d : Cut) :=
  c.b ≤ d.a ∨ d.b ≤ c.a ∨ fits c.a c.b d ∨ fits d.a d.b c

structure Good (o : Outline) (c : Cut) : Prop where
  lt : c.a < c.b
  bound : c.b ≤ o.size
  opp : o.pos c.a ≠ o.pos c.b
  rise : o.level c.b = o.level c.a + 1

structure Mesh (o : Outline) (E : List Cut) : Prop where
  good : ∀ c ∈ E, Good o c
  nested : ∀ c ∈ E, ∀ d ∈ E, apart c d
  cover : ∀ x, x ≤ o.size → ∃ c ∈ E, x = c.a ∨ x = c.b

def touch (o : Outline) (E : List Cut) (i j : Nat) :=
  ∃ c ∈ E, source o c = i ∧ target o c = j

variable {o : Outline} {c : Cut} {E : List Cut}

theorem Good.poles (a : Good o c) :
    (c.top o = c.a ∧ c.bot o = c.b ∨ c.top o = c.b ∧ c.bot o = c.a) ∧
    o.pos (c.top o) = true ∧ o.pos (c.bot o) = false := by
  have opp := a.opp
  cases e : o.pos c.a <;> cases f : o.pos c.b <;> simp_all [Cut.top,Cut.bot]

theorem Good.max (a : Good o c) : c.top o ≤ o.size ∧ c.bot o ≤ o.size := by
  have := a.bound
  have := a.lt
  rcases a.poles.1 with h|h <;> omega

theorem Good.proj (a : Good o c) (s : Slots o) :
    o.u (source o c) = c.top o ∧ o.v (target o c) = c.bot o :=
  ⟨(s.top a.max.1 a.poles.2.1).symm,(s.bot a.max.2 a.poles.2.2).symm⟩

theorem strict_apart {d : Cut} (g : Good o c) (k : Good o d) (n : apart c d)
    (ht : c.top o ≠ d.top o) (hb : c.bot o ≠ d.bot o) :
    Apart (c.top o) (c.bot o) (d.top o) (d.bot o) := by
  have h1 : c.top o ≠ d.bot o := fun h =>
    Bool.noConfusion (g.poles.2.1.symm.trans ((congrArg o.pos h).trans k.poles.2.2))
  have h2 : c.bot o ≠ d.top o := fun h =>
    Bool.noConfusion (g.poles.2.2.symm.trans ((congrArg o.pos h).trans k.poles.2.1))
  have p := g.poles.1
  have q := k.poles.1
  have := g.lt
  have := k.lt
  unfold apart fits at n
  unfold Apart inside
  omega

theorem ribbon (s : Slots o) (m : Mesh o E) :
    Ribbon o.real (touch o E) o.u o.v o.level := by
  constructor
  · intro i j hi hj e
    exact (s.upper hi.2).2.1.symm.trans ((congrArg o.col e).trans (s.upper hj.2).2.1)
  · intro i j hi hj e
    exact (s.lower hi.2).2.1.symm.trans ((congrArg o.col e).trans (s.lower hj.2).2.1)
  · intro i j hi hj e
    exact Bool.noConfusion ((s.upper hi.2).2.2.symm.trans ((congrArg o.pos e).trans
      (s.lower hj.2).2.2))
  · exact s.mirror
  · exact s.turns
  · rintro _ _ _ _ _ _ _ _ ⟨c,hc,rfl,rfl⟩ ⟨d,hd,rfl,rfl⟩ ne neq
    have a := m.good _ hc
    have b := m.good _ hd
    rw [(a.proj s).1,(a.proj s).2,(b.proj s).1,(b.proj s).2]
    exact strict_apart a b (m.nested c hc d hd) (fun e => ne (congrArg o.col e))
      (fun e => neq (congrArg o.col e))
  · rintro _ _ _ _ ⟨c,hc,rfl,rfl⟩
    have a := m.good _ hc
    rw [(a.proj s).1,(a.proj s).2]
    have := a.rise
    have := a.lt
    unfold rise
    rcases a.poles.1 with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> omega

theorem covers (m : Mesh o E) {x : Nat} (h : x ≤ o.size) :
    ∃ c ∈ E, x = c.top o ∨ x = c.bot o := by
  obtain ⟨c,hc,e⟩ := m.cover x h
  exact ⟨c,hc,by have := (m.good _ hc).poles.1; omega⟩

theorem sources (s : Slots o) (m : Mesh o E) (i : Nat) (hi : i ≤ o.n) :
    ∃ c ∈ E, source o c = i := by
  obtain ⟨b,a,t⟩ := s.upper hi
  obtain ⟨c,hc,ct|cb⟩ := covers m b
  · exact ⟨c,hc,by unfold source; rw [← ct,a]⟩
  · rw [cb,(m.good _ hc).poles.2.2] at t
    contradiction

theorem targets (s : Slots o) (m : Mesh o E) (i : Nat) (hi : i ≤ o.n) :
    ∃ c ∈ E, target o c = i := by
  obtain ⟨b,a,t⟩ := s.lower hi
  obtain ⟨c,hc,ct|cb⟩ := covers m b
  · rw [ct,(m.good _ hc).poles.2.1] at t
    contradiction
  · exact ⟨c,hc,by unfold target; rw [← cb,a]⟩

structure Measured (o : Outline) (E W : List Cut) (y : Nat → Nat) : Prop where
  order : Strict o.real (touch o E) y
  sub : W ⊆ E
  all : E ⊆ W
  conservation : ∀ j, Flow.net (source o) (target o) W j = 0

theorem measure (s : Slots o) (m : Mesh o E) : ∃ W y, Measured o E W y := by
  obtain ⟨y,hy⟩ := (ribbon s m).align (List.range (o.n+1))
    (fun i hi => List.mem_range.mpr (Nat.lt_succ_of_le hi.2))
  have down : Flow.Extend E (source o) (target o) :=
    fun _ h _ => sources s m _ (s.colMax (m.good _ h).max.2)
  have up : Flow.Extend E (target o) (source o) :=
    fun _ h _ => targets s m _ (s.colMax (m.good _ h).max.1)
  have inc : Flow.Drops E (target o) (source o) y := by
    intro c hc hz ht
    have b := (m.good _ hc).max
    exact hy.inc ⟨Nat.pos_of_ne_zero ht,s.colMax b.1⟩
      ⟨Nat.pos_of_ne_zero hz,s.colMax b.2⟩ ⟨_,hc,rfl,rfl⟩
  obtain ⟨W,h1,h2,h3⟩ := Flow.positive up down inc
  exact ⟨W,y,hy,h1,h2,h3⟩

#print axioms measure
end Morgan.Disk
