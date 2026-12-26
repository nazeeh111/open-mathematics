import Band

/-! A pulse and all of its transits are exposed together on their
page once their own horizontal hinges are set aside. -/
namespace Morgan.Bank.Road
open Arches

variable {r : Road} {i j k u v x y : Nat} {a b : Bool}

def clearOf (r : Road) (k a : Nat) := k ≠ a ∧ ¬r.transit a k

def allAt (r : Road) (i u v : Nat) : Prop :=
  ∀ b c, Apart u v (r.wall i b) (r.wall (i+1) c)

theorem Good.openBand (g : r.Good) (l : i < r.len) (u : k < r.len) (f : r.straight i)
    (p : i%2=k%2) (t : r.clearOf k i) :
    r.allAt i (r.wall k a) (r.wall (k+1) a) := by
  have z := g.band (a:=a) l u f (Ne.symm t.1) p t.2
  intro b c
  have w := g.along (a:=a) (b:=c) u l p.symm (.inl t.1)
  cases b <;> cases c
  · exact w
  · exact z.trans w
  · exact z.symm.trans w
  exact w

theorem allAt.first (h : r.allAt i u v) (b : Bool) :
    Apart u v (r.wall i false) (r.wall i b) :=
  (h false false).trans (h b false).symm

theorem within_wall (h : r.contains i j) (b : Bool) :
    r.lo i < r.wall j b ∧ r.wall j b < r.hi i := by
  unfold contains lo hi at h
  unfold lo hi
  cases b <;> omega

theorem inside_middle {z : Nat} (a : inside u v x) (b : inside u v y)
    (e : x<z ∧ z<y ∨ y<z ∧ z<x) : inside u v z := by
  unfold inside at *
  omega

theorem allAt.span (h : r.allAt i u v) (f : r.Below i (i+1) ∨ r.Below (i+1) i)
    (d : r.lo i < x ∧ x < r.hi i) (e : r.lo (i+1) < y ∧ y < r.hi (i+1))
    (w : Apart u v x y) : Apart u v (r.wall i false) x := by
  have lw : Apart u v (r.wall i false) (r.lo i) ∧
      Apart u v (r.wall i false) (r.hi i) := by
    rw [lo,hi,Nat.min_def,Nat.max_def]
    (repeat' split) <;> exact ⟨h.first _,h.first _⟩
  have up : Apart u v (r.wall i false) (r.lo (i+1)) ∧
      Apart u v (r.wall i false) (r.hi (i+1)) := by
    rw [lo,hi,Nat.min_def,Nat.max_def]
    (repeat' split) <;> exact ⟨h _ _,h _ _⟩
  constructor
  · intro a
    exact inside_middle (lw.1.mp a) (lw.2.mp a) (.inl d)
  intro a
  rcases f with f|f
  · exact lw.2.mpr (inside_middle a (w.mp a) (.inl ⟨d.2,Nat.lt_trans f e.1⟩))
  exact lw.1.mpr (inside_middle a (w.mp a) (.inr ⟨Nat.lt_trans e.2 f,d.1⟩))

theorem allAt.through (h : r.allAt i u v) (f : r.Below i (i+1) ∨ r.Below (i+1) i)
    (t : r.spans i j) (d : Apart u v (r.wall j b) (r.wall (j+1) b)) :
    Apart u v (r.wall i false) (r.wall j b) := by
  rcases t with ⟨x,y⟩|⟨x,y⟩
  · exact h.span f (within_wall x b) (within_wall y b) d
  exact (h.span f (within_wall x b) (within_wall y b) d.symm).trans d.symm

def touch (r : Road) (i j : Nat) := i=j ∨ r.transit i j

theorem Good.faceTogether (g : r.Good) (l : i < r.len) (h : j < r.len) (u : k < r.len)
    (f : r.straight i) (p : i%2=k%2) (t : r.clearOf k i) (s : r.touch i j) :
    Apart (r.wall k a) (r.wall (k+1) a) (r.wall i false) (r.wall j b) ∧
    Apart (r.wall k a) (r.wall (k+1) a) (r.wall i false) (r.wall (j+1) b) := by
  have e := g.openBand (a:=a) l u f p t
  rcases s with rfl|s
  · exact ⟨e.first _,e _ _⟩
  have z : k≠j := by intro c; subst k; exact t.2 s
  have d := g.along (a:=a) (b:=b) u h (p.symm.trans s.1) (.inl z)
  have q := e.through ((g.separated l).mp f) s.2 d
  exact ⟨q,q.trans d⟩

end Morgan.Bank.Road
