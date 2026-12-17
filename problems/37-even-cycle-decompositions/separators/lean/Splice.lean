import Std

/-!
A path is specified by its edge predicate, the degrees on its support
and connectivity under incidence. No orientation is needed. Signs are
summed by a weight function on edge sets, additive on disjoint unions.
All theorems are uniform in the types of the vertices and edges.
-/
namespace Triples

abbrev Part (E : Type) := E → Prop
def union {E : Type} (p q : Part E) : Part E := fun e => p e ∨ q e
def Apart {E : Type} (p q : Part E) : Prop := ∀ e, p e → q e → False
def Sub {E : Type} (p q : Part E) : Prop := ∀ e, p e → q e

structure Graph (V E : Type) where
  atV : V → E → Prop
  weight : Part E → Bool
  add : ∀ {p q}, Apart p q → weight (union p q) = (weight p ^^ weight q)

namespace Graph
variable {V E : Type} (g : Graph V E)
def Live (p : Part E) (v : V) : Prop := ∃ e, p e ∧ g.atV v e
def One (p : Part E) (v : V) : Prop :=
  ∃ e, p e ∧ g.atV v e ∧ ∀ f, p f → g.atV v f → f = e
def Two (p : Part E) (v : V) : Prop :=
  ∃ e f, e ≠ f ∧ p e ∧ g.atV v e ∧ p f ∧ g.atV v f ∧
      ∀ u, p u → g.atV v u → u = e ∨ u = f

/-- Every label constant across shared incidences is constant on the part. -/
def Connected (p : Part E) : Prop :=
  ∀ lab : E → Prop,
    (∀ v e f, p e → p f → g.atV v e → g.atV v f → lab e → lab f) →
    ∀ e f, p e → p f → lab e → lab f

structure Path (a b : V) (p : Part E) : Prop where
  ne : a ≠ b
  conn : g.Connected p
  start : g.One p a
  stop : g.One p b
  inside : ∀ v, v ≠ a → v ≠ b → g.Live p v → g.Two p v

structure Cycle (p : Part E) : Prop where
  nonempty : ∃ e, p e
  conn : g.Connected p
  deg : ∀ v, g.Live p v → g.Two p v

inductive Decomposed : Part E → Prop where
  | empty : Decomposed (fun _ => False)
  | cycle {p} : g.Cycle p → g.weight p = false → Decomposed p
  | join {p q} : Apart p q → Decomposed p → Decomposed q → Decomposed (union p q)

variable {g : Graph V E} {p q : Part E} {a b c : V}

theorem connectedUnion (hp : g.Connected p) (hq : g.Connected q)
    (xa : g.Live p a) (ya : g.Live q a) : g.Connected (union p q) := by
  obtain ⟨x,px,ax⟩ := xa
  obtain ⟨y,qy,ay⟩ := ya
  intro lab same e f pe pf tag
  have u := hp lab (fun v i j hi hj => same v i j (.inl hi) (.inl hj))
  have w := hq lab (fun v i j hi hj => same v i j (.inr hi) (.inr hj))
  rcases pe with h|h <;> rcases pf with k|k
  · exact u e f h k tag
  · exact w y f qy k (same a x y (.inl px) (.inr qy) ax ay (u e x h px tag))
  · exact u x f px k (same a y x (.inr qy) (.inl px) ay ax (w e y h qy tag))
  · exact w e f h k tag

theorem combineEnds (d : Apart p q) (l : g.One p a) (r : g.One q a) :
    g.Two (union p q) a := by
  obtain ⟨x,px,ax,ux⟩ := l
  obtain ⟨y,qy,ay,uy⟩ := r
  refine ⟨x,y,fun e => d _ (e ▸ px) qy,.inl px,ax,.inr qy,ay,?_⟩
  intro u hu au
  exact hu.elim (fun h => .inl (ux _ h au)) (fun h => .inr (uy _ h au))

theorem splice (lp : g.Path a b p) (lq : g.Path a b q) (d : Apart p q)
    (meet : ∀ v, g.Live p v → g.Live q v → v = a ∨ v = b) :
    g.Cycle (union p q) := by
  obtain ⟨x,px,ax,_⟩ := lp.start
  obtain ⟨y,qy,ay,_⟩ := lq.start
  refine ⟨⟨x,.inl px⟩,
      connectedUnion lp.conn lq.conn (a := a) ⟨x,px,ax⟩ ⟨y,qy,ay⟩,?_⟩
  intro v live
  by_cases ha : v = a
  · exact ha.symm ▸ combineEnds d lp.start lq.start
  by_cases hb : v = b
  · exact hb.symm ▸ combineEnds d lp.stop lq.stop
  have no (h : g.Live p v) (k : g.Live q v) : False := (meet v h k).elim ha hb
  obtain ⟨e,pe,ve⟩ := live
  rcases pe with pe|qe
  · have h : g.Live p v := ⟨e,pe,ve⟩
    obtain ⟨i,j,dij,pi,vi,pj,vj,all⟩ := lp.inside v ha hb h
    refine ⟨i,j,dij,.inl pi,vi,.inl pj,vj,?_⟩
    intro k hk vk
    exact all k (hk.resolve_right (fun qk => no h ⟨k,qk,vk⟩)) vk
  · have h : g.Live q v := ⟨e,qe,ve⟩
    obtain ⟨i,j,dij,qi,vi,qj,vj,all⟩ := lq.inside v ha hb h
    refine ⟨i,j,dij,.inr qi,vi,.inr qj,vj,?_⟩
    intro k hk vk
    exact all k (hk.resolve_left (fun pk => no ⟨k,pk,vk⟩ h)) vk

theorem balancedSplice (lp : g.Path a b p) (lq : g.Path a b q) (d : Apart p q)
    (meet : ∀ v, g.Live p v → g.Live q v → v = a ∨ v = b)
    (w : g.weight p = g.weight q) : g.Decomposed (union p q) := by
  refine .cycle (splice lp lq d meet) ?_
  rw [g.add d,w,Bool.xor_self]

/-- A side with a path from a to b and its complementary part. -/
structure Split (s u v : Part E) : Prop where
  whole : ∀ e, s e ↔ u e ∨ v e
  sep : Apart u v

theorem joinSplit {s t x y : Part E} (d : Apart s t)
    (l : Split s p x) (r : Split t q y)
    (z : g.Decomposed (union p q)) (w : g.Decomposed (union x y)) :
    g.Decomposed (union s t) := by
  have sep : Apart (union p q) (union x y) := by
    intro e h k
    rcases h with h|h <;> rcases k with k|k
    · exact l.sep e h k
    · exact d e ((l.whole e).mpr (.inl h)) ((r.whole e).mpr (.inr k))
    · exact d e ((l.whole e).mpr (.inr k)) ((r.whole e).mpr (.inl h))
    · exact r.sep e h k
  have eq : union s t = union (union p q) (union x y) := by
    funext e
    simp only [union,l.whole,r.whole]
    exact propext (or_or_or_comm)
  rw [eq]
  exact .join sep z w

theorem joinPath {s t x y : Part E} (d : Apart s t)
    (l : Split s p x) (r : Split t q y)
    (lp : g.Path a b p) (lq : g.Path a b q)
    (meet : ∀ v, g.Live p v → g.Live q v → v = a ∨ v = b)
    (w : g.weight p = g.weight q) (rest : g.Decomposed (union x y)) :
    g.Decomposed (union s t) :=
  joinSplit d l r
    (balancedSplice lp lq (fun e pe qe =>
      d e ((l.whole e).mpr (.inl pe)) ((r.whole e).mpr (.inl qe))) meet w) rest

end Graph
end Triples
