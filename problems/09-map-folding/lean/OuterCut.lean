import ExitOrder

/-! Cut a band just before the outermost available container of the
higher arm. This never divides a column. A strict interior is a band. -/
namespace Ribbon

noncomputable section
open Classical
variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN} {s t : Bool}

variable {M P : SetN} {w' : Order} {K : Nat} {r u' : Bool}

open Cut Zone

theorem Legal.interior (h : Legal n w) (d : u≤n) : Band n w (encl w u) := by
  constructor
  intro i j k _ _ l a b t s r g c
  apply t
  apply (h.inside d l g).mp
  unfold under
  rw [mid.bounds]
  have p := wall_bounds w i s
  have x := wall_bounds w j r
  unfold encl at a b;unfold mid at c
  change low w u < _ ∧ _ < high w u
  omega

def half (w : Order) (B : SetN) (K : Nat) (s : Bool) (i : Nat) :=
  B i ∧ (if s then K≤low w i else high w i<K)

theorem Band.half_band (b : Band n w B) (_h : Legal n w)
    (ok : ∀ i, i≤n → B i → high w i<K ∨ K≤low w i) (s : Bool) :
    Band n w (half w B K s) := by
  constructor
  intro i j k l a m r z y u v p t
  have c : B k := Classical.byContradiction fun d => b.outside l a m r.1 z.1 d u v p t
  have j1 := ok k m c
  have := wall_bounds w i u;have := wall_bounds w j v;have := wall_bounds w k p
  apply y
  refine ⟨c,?_⟩
  have x := r.2;have d := z.2
  unfold mid at t
  cases s <;> simp only [if_true,if_false,Bool.false_eq_true] at x d ⊢ <;> omega

theorem Band.cut_place (_b : Band n w B) (h : Legal n w)
    (a : i≤n) (c : j≤n) (y : B j) (d : Ribbon.below w i j)
    (s : ∀ k, k≤n → B k → encl w k i → ¬encl w k j) :
    ∃ K, high w i<K ∧ K≤low w j ∧ ∀ x, x≤n → B x → high w x<K ∨ K≤low w x := by
  let R := fun x => x≤n ∧ B x ∧ (x=j ∨ encl w x j)
  obtain ⟨z,⟨l,u,v⟩,r⟩ := minBy (P:=R) (low w) ⟨j,c,y,.inl rfl⟩
  have t : high w i < low w z := by
    rcases v with rfl|v
    · exact d
    have e := h.order a
    have f := h.order c
    have q : i≠z := by intro o;subst z;exact (show sep w i j from .inl d).out v
    rcases h.lam a l q with (a|a)|a|a
    · exact a
    · unfold Ribbon.below at a d;unfold encl at v;omega
    · exact False.elim ((show sep w i j from .inl d).out (a.trans v))
    exact False.elim (s z l u a v)
  refine ⟨low w z,t,r _ ⟨c,y,.inl rfl⟩,?_⟩
  intro x g d1
  by_cases eq : x=z
  · subst x;exact .inr (Nat.le_refl _)
  rcases h.lam g l eq with (a|a)|a|a
  · exact .inl a
  · have := h.order l;unfold Ribbon.below at a;omega
  · have e : encl w x j := v.elim (fun q => q ▸ a) (a.trans)
    exact .inr (r _ ⟨g,d1,.inr e⟩)
  exact .inr (Nat.le_of_lt a.1)

def cutting (h : Legal n w) (b : Band n w B) (K : Nat)
    (d : ∀ i, i≤n → B i → high w i<K ∨ K≤low w i) : Two where
  n := n
  w := w
  part := half w B K
  ok := h
  band := b.half_band h d
  apart i l s a c := by
    have x := a.2
    have y := c.2
    have := h.order l
    cases s <;> simp only [Bool.not_true,Bool.not_false,if_true,if_false,
      Bool.false_eq_true] at x y <;> omega
  sep i j _ _ s a c := by
    have x := a.2
    have y := c.2
    cases s <;> simp only [Bool.not_true,Bool.not_false,if_true,if_false,
      Bool.false_eq_true, Ribbon.sep,below] at x y ⊢ <;> omega

def Well (n : Nat) (w : Order) (B : SetN) :=
  ∀ {i j p}, Edge n p i j → B i → ¬B j → Line n w p i

theorem cutting_clear (h : Legal n w) (b : Band n w B) (p : Well n w B)
    (K : Nat) (d : ∀ i, i≤n → B i → high w i<K ∨ K≤low w i) :
    (cutting h b K d).clearOutside := by
  let t := cutting h b K d
  intro s x y g v l
  have a : B (home (half w B K s) x) := g.inn.1
  have c : ¬B (away (half w B K s) x) := by
    intro e
    apply v
    apply Two.paired (t:=t) (b:=s) g
    have z := d (away (half w B K s) x) g.edge.right e
    have u : ¬ half w B K s (away (half w B K s) x) := g.out
    change half w B K (!s) (away (half w B K s) x)
    cases s <;> simp only [half,Bool.not_true,Bool.not_false,if_true,if_false,
      Bool.false_eq_true] at u ⊢
    · exact ⟨e,z.resolve_left (fun t => u ⟨e,t⟩)⟩
    exact ⟨e,z.resolve_right (fun t => u ⟨e,t⟩)⟩
  exact no_lower_branch g (p g.edge a c) l

theorem cut_edge (h : Legal n w) (m : Best n w) (b : Band n w B) (p : Well n w B)
    (e : Edge n k i j) (a : B i) (c : B j) (z : below w i j)
    (s : ∀ u, u≤n → B u → encl w u i → ¬encl w u j) :
    Two.Linear n w (edge i j) := by
  obtain ⟨K,x,y,d⟩ := b.cut_place h e.left e.right c z s
  let t := cutting h b K d
  have g : t.part false i := ⟨a,x⟩
  have f : t.part true j := ⟨c,y⟩
  have l : t.cross (edge i j) := by
    refine ⟨(e.gate g (t.apart j e.right true f)).1,?_⟩
    rw [show edge i j=edge j i by unfold edge;omega]
    exact (e.rev.gate f (t.apart i e.left false g)).1
  exact allCrossings (cutting_clear h b p K d) m l

theorem linearCuts (h : Legal n w) (m : Best n w) (b : Band n w B) (p : Well n w B)
    (e : Edge n k i j) (a : B i) (c : B j) (z : sep w i j)
    (s : ∀ u, u≤n → B u → encl w u i → ¬encl w u j) :
    Two.Linear n w (edge i j) := by
  rcases z with z|z
  · exact cut_edge h m b p e a c z s
  rw [show edge i j=edge j i by unfold edge;omega]
  exact cut_edge h m b p e.rev c a z (fun u l v y t => s u l v t y)

#print axioms linearCuts

end

end Ribbon
