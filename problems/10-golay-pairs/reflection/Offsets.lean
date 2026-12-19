import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-! The equations, index bounds and order reconstruction in the sparse
difference search. All polynomial identities hold over commutative rings. -/
namespace GolayOffsets
set_option Elab.async false
set_option maxHeartbeats 2000000
open Finset

section Algebra
variable {K : Type*} [CommRing K]

theorem displaced {p q x y a b c d J U : K}
    (h : a+c=U) (j : a+b+c+d=J) (l : x*a+y*c=p) (r : x*b+y*d=q) :
    (p+q)*U=J*p+(y-x)*(a*d-b*c) ∧ p=x*U+(y-x)*c := by
  rw [←l,←r,←j,←h]
  constructor <;> ring

theorem secondSelector (a b c d x y : K) :
    (1-x)*(a+y*d)=a+x*b+y*d+x*y*c-x*((a+b)+y*(c+d)) := by ring

/-- Signed form of the rank-one shear, with direction (1,-1).
In characteristic two the two signs agree. -/
def shear (x u v : K) : K × K := (u+x*(u+v),v-x*(u+v))

theorem remove (x u v : K) :
    shear (-x) (shear x u v).1 (shear x u v).2 = (u,v) := by
  apply Prod.ext <;> simp only [shear] <;> ring

theorem one (x : K) :
    (shear x 1 (-1)).1 + (shear x 1 (-1)).2 = 0 := by
  simp only [shear]
  ring

theorem two (x y z : K) :
    let c := shear y 1 (-1)
    let d := shear x c.1 (z*c.2)
    d.1 + d.2 = 1-z := by
  dsimp [shear]
  ring

end Algebra

/-- Each pair of matched sites and its reflection contributes two
distinct left endpoints in the interval of width 2m-g. -/
theorem starts {m k g : ℕ} {S T : Finset ℕ}
    (sizes : S.card + T.card + k = m)
    (nonempty : k<m) (dis : Disjoint S T)
    (inside : ∀ x ∈ S ∪ T, x+g < 2*m) : g≤m+k := by
  have small : S ∪ T ⊆ range (2*m-g) := by
    intro x hx
    rw [mem_range]
    have := inside x hx
    omega
  have h := card_le_card small
  rw [card_union_of_disjoint dis,card_range] at h
  omega

/-- a and b translate the two individually normalized rows. -/
def Position (a b : ℤ) : Prop :=
  (a=b ∧ a<0) ∨ (a=0 ∧ 0<b) ∨ (b=0 ∧ 0<a)

section Indices
variable {a b d e f s t L m k D N : ℤ}

theorem bounds (n : N=2*m-1) (length : s+t+L=N) (gap : 1≤s ∧ s<m)
    (span : d=L+a+b) (deg : D=d+t) (position : Position a b)
    (domino : -(m+k)≤s+a-b ∧ s+a-b≤m+k)
    (distinct : s+a-b≠0) (low : e=D-a) (high : f=N+a)
    (nz : 0<d ∧ 0<t) :
    D≤N+m+k ∧ e+f=N+D ∧ 0<e ∧ m≤f ∧ e≠f ∧
    (e≤f ∨ (a=0 ∧ f=N ∧ e=D ∧ N<D)) ∧
    (e<m → a=b ∧ a<0 ∧ 2*e≥m+D) := by
  unfold Position at position
  omega

theorem uniqueOrder (n : N=2*m-1) (length : s+t+L=N) (gap : 1≤s)
    (span : d=L+a+b) (deg : D=d+t) (position : Position a b)
    (low : e=D-a) (high : f=N+a) :
    (N<D ∧ min e f=N → a=0) ∧
    (¬(N<D ∧ min e f=N) → a=D-min e f) := by
  unfold Position at position
  omega

theorem smaller (n : N=2*m-1) (length : s+t+L=N) (gap : 1≤s ∧ s<m)
    (span : d=L+a+b) (deg : D=d+t) (position : a=b ∧ a<0)
    (low : e=D-a) (below : e<m) (width : m≤85) (pos : 0<D) :
    max 1 ((N-D-m+2)/2) ≤ -a ∧
    -a ≤ min (m-1-D) ((N-D-1)/2) ∧ N-e<128 := by
  omega

end Indices

#print axioms displaced
#print axioms secondSelector
#print axioms remove
#print axioms one
#print axioms two
#print axioms starts
#print axioms bounds
#print axioms uniqueOrder
#print axioms smaller
end GolayOffsets
