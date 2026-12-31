import RayExchange

/-! Linear exits are all the edges from strict descendants of a column
to non-descendants on a specified page, compared by their inside arms. -/
namespace Ribbon

noncomputable section
open Classical
variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN} {s t : Bool}

variable {M P : SetN} {w' : Order} {K : Nat} {r u' : Bool}

open Cut.Two Zone

def comparable (w : Order) (a b : Nat) := a=b ∨ encl w a b ∨ encl w b a
def Line (n : Nat) (w : Order) (p i : Nat) :=
  ∀ {a b c d}, Edge n p a b → Edge n p c d →
    encl w i a → ¬encl w i b → encl w i c → ¬encl w i d → comparable w a c

def External (n : Nat) (w : Order) (u : Nat) :=
  ∀ {p i j}, Edge n p i j → (u=i ∨ encl w u i) → u≠j → ¬encl w u j → Line n w p i

def Turns (n : Nat) (w : Order) (u : Nat) :=
  ∀ {p v}, Edge n p u v → encl w u v → Line n w p u

theorem Legal.lineRay (h : Legal n w) (e : Edge n p i j)
    (z : sep w i j) (f : Linear n w (edge i j)) : Line n w p i := by
  intro a b c d r s a1 b1 c1 d1
  have u := h.mate_ray e r z a1 b1
  have v := h.mate_ray e s z c1 d1
  have m := (e.split_iff r).mpr (.inl ⟨a1,u⟩)
  have k := (e.split_iff s).mpr (.inl ⟨c1,v⟩)
  rcases f _ _ r.le s.le m k with x|x|x
  · have t : a=c ∨ a=d := by
      have := r.either;have := s.either;omega
    exact .inl (t.resolve_right fun y => d1 (y ▸ a1))
  · rcases (r.split_iff s).mp x with w|w
    · exact .inr (.inl w.1)
    exact False.elim (d1 (a1.trans w.1))
  rcases (s.split_iff r).mp x with w|w
  · exact .inr (.inr w.1)
  exact False.elim (b1 (c1.trans w.1))

theorem Legal.lineTurn (h : Legal n w) (e : Edge n p i j)
    (z : encl w j i) (f : Line n w p j) : Line n w p i := by
  intro a b c d r s a1 b1 c1 d1
  exact f r s (z.trans a1) (h.mate_out e r z a1 b1)
    (z.trans c1) (h.mate_out e s z c1 d1)

theorem Legal.lineSibling (h : Legal n w) (e : Edge n p i j)
    (z : sep w i j) (f : Line n w p i) : Linear n w (edge i j) := by
  have orient (k : Nat) (l : k<n) (r : split w (edge i j) k) :
      ∃ a b, Edge n p a b ∧ edge a b=k ∧ encl w i a ∧ encl w j b := by
    have g := forward l
    rw [← r.1,← e.page] at g
    have a := e.split_iff (w:=w) g
    rw [show edge k (k+1)=k by unfold edge;omega] at a
    rcases a.mp r with b|b
    · exact ⟨_,_,g,by unfold edge;omega,b⟩
    exact ⟨_,_,g.rev,by unfold edge;omega,b⟩
  intro k l b d r s
  obtain ⟨a1,b1,y,rfl,u,v⟩ := orient k b r
  obtain ⟨a2,b2,t,rfl,w1,w2⟩ := orient l d s
  rcases f y t u (z.rev.exc v) w1 (z.rev.exc w2) with q|q|q
  · subst a2;rw [y.one t];exact .inl rfl
  · exact .inr (.inl ((y.split_iff t).mpr (.inl ⟨q,h.mate_ray y t ((z.ins u).rev.ins v).rev q
      (fun c => z.rev.exc w2 (u.trans c))⟩)))
  exact .inr (.inr ((t.split_iff y).mpr (.inl ⟨q,h.mate_ray t y ((z.ins w1).rev.ins w2).rev q
    (fun c => z.rev.exc v (w1.trans c))⟩)))

namespace Zone
variable {q : Zone}

theorem of_compare (a : q.gate i) (b : q.gate j) (p : i%2=j%2)
    (e : Ribbon.comparable q.w (q.h i) (q.h j)) : q.weak i j ∨ q.weak j i := by
  rcases e with e|e|e
  · exact .inl (.inl (Classical.byContradiction fun d => distinct a b p d e))
  · exact .inl (.inr ⟨a,b,p,e⟩)
  exact .inr (.inr ⟨b,a,p.symm,e⟩)

theorem above.leaves (a : q.above x i) : ¬encl q.w (q.h x) (q.out i) :=
  fun d => a.bot.out (q.band.down a.top.edge.left a.bot.edge.right a.top.inn d)

theorem sibling_eq (a : q.child x i) (b : q.child x j)
    (c : q.weak i j ∨ q.weak j i) : i=j := by
  rcases c with (r|r)|(r|r)
  · exact r
  · exact False.elim (a.sib b r)
  · exact r.symm
  exact False.elim (b.sib a r)

theorem no_lower_branch (a : q.gate x) (e : Line q.n q.w (x%2) (q.h x))
    (r : q.weak x y) : ¬q.branch y := by
  rintro ⟨i,j,b,c,d⟩
  have g : q.gate y := r.elim (fun z => z ▸ a) above.bot
  have v := r.through (b.edge g)
  have u := r.through (c.edge g)
  have h1 := v.bot.edge
  have h2 := u.bot.edge
  rw [← v.page] at h1
  rw [← u.page] at h2
  exact d (sibling_eq b c (of_compare v.bot u.bot (v.page.symm.trans u.page)
    (e h1 h2 v.ins v.leaves u.ins u.leaves)))

end Zone
#print axioms Zone.no_lower_branch

end

end Ribbon
