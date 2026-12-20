import Splice

/-!
Terminal offers defined by actual paths and residual cycle decompositions.
The two sides live in one graph, on edge-disjoint subgraphs sharing at
most the three named vertices. Offers may use unrelated choices of paths.
-/
namespace Triples.Graph
variable {V E : Type} (g : Graph V E)

structure Boundary (s t : Part E) (a b c : V) : Prop where
  apart : Apart s t
  meet : ∀ v, g.Live s v → g.Live t v → v = a ∨ v = b ∨ v = c

def TwoPaths (s : Part E) (a b c : V) (x : Bool) : Prop :=
  ∃ u w z r : Part E, Split s u z ∧ Split z w r ∧
    g.Path a b u ∧ ¬ g.Live u c ∧ g.weight u = x ∧
    g.Path a b w ∧ g.weight w = (!x) ∧ g.Decomposed r

def ThreePaths (s : Part E) (a b c : V) (x y z : Bool) : Prop :=
  ∃ u v w r e f : Part E, Split s u e ∧ Split e v f ∧ Split f w r ∧
    g.Path b c u ∧ ¬ g.Live u a ∧ g.weight u = x ∧
    g.Path c a v ∧ ¬ g.Live v b ∧ g.weight v = y ∧
    g.Path a b w ∧ ¬ g.Live w c ∧ g.weight w = z ∧ g.Decomposed r

def Offers (s : Part E) (a b c : V) (x y z : Bool) : Prop :=
  g.ThreePaths s a b c x y z ∧ g.TwoPaths s b c a x ∧
  g.TwoPaths s c a b y ∧ g.TwoPaths s a b c z

variable {g : Graph V E} {s t u v w r p q : Part E} {a b c : V} {x y z : Bool}

theorem Split.first (d : Split s u v) : Sub u s := fun e h => (d.whole e).mpr (.inl h)
theorem Split.last (d : Split s u v) : Sub v s := fun e h => (d.whole e).mpr (.inr h)

theorem Split.exchange (h : Split s u v) (k : Split v w r) :
    Split s w (union u r) ∧ Split (union u r) u r := by
  refine ⟨⟨?_,?_⟩,⟨fun _ => Iff.rfl,?_⟩⟩
  · intro e
    rw [h.whole,k.whole]
    exact or_left_comm
  · intro e a b
    exact b.elim (fun x => h.sep e x (k.first e a)) (k.sep e a)
  · exact fun e a b => h.sep e a (k.last e b)

theorem Boundary.narrow (d : g.Boundary s t a b c) (l : Sub p s) (r : Sub q t) :
    g.Boundary p q a b c := by
  refine ⟨fun e h k => d.apart _ (l e h) (r e k),?_⟩
  rintro v ⟨i,pi,vi⟩ ⟨j,qj,vj⟩
  exact d.meet v ⟨i,l i pi,vi⟩ ⟨j,r j qj,vj⟩

theorem Boundary.rotate (d : g.Boundary s t a b c) : g.Boundary s t b c a := by
  refine ⟨d.apart,?_⟩
  intro v h k
  exact (d.meet v h k).elim (fun va => .inr (.inr va)) (fun w =>
    w.elim Or.inl (fun vc => .inr (.inl vc)))

private theorem removePath (d : g.Boundary s t a b c)
    (l : Split s u p) (r : Split t v q) (L : g.Path a b u) (R : g.Path a b v)
    (av : ¬ g.Live u c ∨ ¬ g.Live v c) (eq : g.weight u = g.weight v)
    (rest : g.Boundary p q a b c → g.Decomposed (union p q)) :
    g.Decomposed (union s t) := by
  refine joinPath d.apart l r L R ?_ eq (rest (d.narrow l.last r.last))
  intro j h k
  rcases (d.narrow l.first r.first).meet j h k with ha|hb|hc
  · exact .inl ha
  · exact .inr hb
  · subst j
    exact False.elim (av.elim (fun f => f h) (fun f => f k))

theorem closeTwo (d : g.Boundary s t a b c)
    (l : g.TwoPaths s a b c x) (r : g.TwoPaths t a b c y) (h : x ≠ y) :
    g.Decomposed (union s t) := by
  obtain ⟨u,w,u',s',lu,lw,hu,au,xu,hw,xw,S⟩ := l
  obtain ⟨v,q,v',t',rv,rq,hv,av,yv,hq,yq,T⟩ := r
  have e : x = (!y) ∧ (!x) = y :=
    (show ∀ i j : Bool, i ≠ j → i = (!j) ∧ (!i) = j by decide) x y h
  obtain ⟨d1,d2⟩ := rv.exchange rq
  refine removePath d lu d1 hu hq (.inl au) (xu.trans (e.1.trans yq.symm)) ?_
  intro k
  refine removePath k lw d2 hw hv (.inr av) (xw.trans (e.2.trans yv.symm)) ?_
  exact fun m => .join m.apart S T

theorem closeThree (d : g.Boundary s t a b c)
    (l : g.ThreePaths s a b c x y z) (r : g.ThreePaths t a b c x y z) :
    g.Decomposed (union s t) := by
  obtain ⟨u,v,w,s',m,n,lu,lv,lw,hu,au,xu,hv,av,yv,hw,aw,zw,S⟩ := l
  obtain ⟨i,j,k,t',o,p,ri,rj,rk,hi,_,xi,hj,_,yj,hk,_,zk,T⟩ := r
  refine removePath d.rotate lu ri hu hi (.inl au) (xu.trans xi.symm) ?_
  intro d'
  refine removePath d'.rotate lv rj hv hj (.inl av) (yv.trans yj.symm) ?_
  intro d''
  refine removePath d''.rotate lw rk hw hk (.inl aw) (zw.trans zk.symm) ?_
  exact fun m' => .join m'.apart S T

/-- The direct gluing implication uses no restriction on the number of
residual cycles. Repeated visits at the unused terminal are excluded. -/
theorem close {i j k : Bool} (d : g.Boundary s t a b c)
    (l : g.Offers s a b c x y z) (r : g.Offers t a b c i j k) :
    g.Decomposed (union s t) := by
  by_cases h : x = i
  · subst i
    by_cases h : y = j
    · subst j
      by_cases h : z = k
      · subst k
        exact closeThree d l.1 r.1
      · exact closeTwo d l.2.2.2 r.2.2.2 h
    · exact closeTwo d.rotate.rotate l.2.2.1 r.2.2.1 h
  · exact closeTwo d.rotate l.2.1 r.2.1 h

end Triples.Graph
