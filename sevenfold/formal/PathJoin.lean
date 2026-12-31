import Diagonal
import Join

/-! Coordinates, adjacency, and the arithmetic at a single common side.
    The geometric reduction to the two possible orders of the axes is
    separate, as is the justification of the tilted-window coordinates. -/
namespace Diagonal
open Strips (normal displacement divides_first)

def xAt (r : Int) := 1 + (r+1)/4 + r/4
def yAt (r : Int) := (r+2)/4 + (r+3)/4

theorem indices (m x y : Int) :
    Piece m 0 x y ↔ ∃ r : Int, 0≤r ∧ r<8*m-1 ∧ x=xAt r ∧ y=yAt r := by
  unfold Piece Rule xAt yAt
  constructor
  · intro h
    refine ⟨x+y-1,?_⟩
    omega
  · rintro ⟨r,z,b,hx,hy⟩
    omega

theorem reflected {m : Int} (hm : 1<m) (x y : Int) :
    Piece m (2*m) x y ↔ Piece m 0 y x := by
  unfold Piece Rule
  omega

theorem rank (r : Int) : xAt r + yAt r = r+1 := by
  unfold xAt yAt
  omega

theorem step (r : Int) :
    if r%4<2 then xAt (r+1)=xAt r ∧ yAt (r+1)=yAt r+1
    else xAt (r+1)=xAt r+1 ∧ yAt (r+1)=yAt r := by
  unfold xAt yAt
  split <;> omega

/-- Nonconsecutive tiles are never side neighbors. If they meet at a
    point, the intervening square contains that point as well. -/
theorem contact {r s : Int} (lt : r+1<s)
    (left : xAt s ≤ xAt r+1) (up : yAt s ≤ yAt r+1) :
    s=r+2 ∧ xAt s=xAt r+1 ∧ yAt s=yAt r+1 ∧
    ((xAt (r+1)=xAt r ∧ yAt (r+1)=yAt s) ∨
     (xAt (r+1)=xAt s ∧ yAt (r+1)=yAt r)) := by
  have a := rank r
  have b := rank s
  have t := step r
  split at t <;> omega

def matchAxes (d e x y : Int) := x%4=2 ∧ d ∣ x/2 ∧ y%4=0 ∧ e ∣ y/2
def possible (d e : Int) (q : Int × Int) :=
  matchAxes d e q.1 q.2 ∨ matchAxes d e q.2 q.1

theorem bounded {m i : Int} {u : Int × Int} (p : Piece m i u.1 u.2) :
    -1 ≤ u.1-u.2 ∧ u.1-u.2 ≤ 1 := by
  unfold Piece Rule at p
  omega

theorem sideBound {m : Int} {u v n t : Int × Int}
    (a : Piece m 0 u.1 u.2) (b : Piece m (2*m) v.1 v.2)
    (c : normal n) (f : normal t) :
    let q := displacement u v n t; -4 ≤ q.1-q.2 ∧ q.1-q.2 ≤ 4 := by
  have e1 := bounded (u:=u) a
  have e2 := bounded (u:=v) b
  have small (w : Int × Int) (hw : normal w) :
      -1 ≤ w.1-w.2 ∧ w.1-w.2 ≤ 1 := by
    rcases hw with rfl|rfl|rfl|rfl <;> decide
  have e3 := small _ c
  have e4 := small _ f
  dsimp only
  unfold displacement
  split <;> (try split) <;> dsimp <;> omega

theorem ordered {m d e a b x y : Int} (hm : m=d*e) (hm' : m=a*b)
    (pd : 0<d) (pa : 0<a) (s : -4≤x-y ∧ x-y≤4)
    (f : matchAxes d e x y) (g : matchAxes a b x y) : d=a ∧ e=b := by
  obtain ⟨hx,di,hy,ej⟩ := f
  obtain ⟨_,ai,_,bj⟩ := g
  have r : x/2-y/2=1 ∨ x/2-y/2= -1 := by omega
  have w := divides_first hm r ej ai (show a∣m from ⟨b,hm'⟩)
  have z := divides_first hm' r bj di (show d∣m from ⟨e,hm⟩)
  have eq : d=a := by
    have := Int.le_of_dvd pd w
    have := Int.le_of_dvd pa z
    omega
  subst a
  exact ⟨rfl,Int.eq_of_mul_eq_mul_left (by omega) (hm.symm.trans hm')⟩

theorem one_factor_pair {m d e a b : Int} {u v n t : Int × Int}
    (hm : m=d*e) (hm' : m=a*b) (pd : 0<d) (pa : 0<a)
    (p : Piece m 0 u.1 u.2) (q : Piece m (2*m) v.1 v.2)
    (hn : normal n) (ht : normal t)
    (f : possible d e (displacement u v n t))
    (g : possible a b (displacement u v n t)) : d=a ∧ e=b := by
  have s := sideBound (u:=u) (v:=v) p q hn ht
  rcases f with f|f <;> rcases g with g|g
  · exact ordered hm hm' pd pa s f g
  · unfold matchAxes at *
    omega
  · unfold matchAxes at *
    omega
  · exact ordered hm hm' pd pa (by omega) f g

/-- The first window corner met in a norm-five development has the
    wrong parity for the turn that would have to occupy it. All
    coordinates in this lemma are doubled to avoid fractions. -/
theorem corner_parity {x j : Int} (even : x%2=0)
    (hit : (-(3+2*j)=2*x+5 ∧ j%2=1) ∨ (-(3+2*j)=2*x-5 ∧ j%2=0)) :
    False := by omega

#print axioms indices
#print axioms contact
#print axioms one_factor_pair
#print axioms corner_parity
end Diagonal
