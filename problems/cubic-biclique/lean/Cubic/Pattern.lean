import Cubic.Graph

/-! The two neighbourhoods occurring in a simultaneous deletion. -/

namespace Cubic.Edges
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def nbr (E : Edges V) (w : V) : Finset V := univ.filter (E.Adj w)
noncomputable def wing (E : Edges V) (w t : V) : Finset V := (E.nbr w).erase t

def Clear (E : Edges V) (w : V) : Prop :=
  ∀ v, E.Adj w v → ¬ (E.drop w).Tri v

structure Pair (E : Edges V) (w t : V) : Prop where
  join : E.Adj w t
  left : E.Tri w
  right : E.Tri t
  separate : Disjoint (E.wing w t) (E.wing t w)
  left_complete : ∀ u ∈ E.wing w t, ∀ v ∈ E.wing w t, u ≠ v → E.Adj u v
  right_complete : ∀ u ∈ E.wing t w, ∀ v ∈ E.wing t w, u ≠ v → E.Adj u v
  closed : ∀ u v, E.Tri u → E.Adj u v → E.Tri v
  clears : ∀ u ∈ E.wing w t ∪ E.wing t w, ¬ ((E.drop w).drop t).Tri u

def Four (E : Edges V) (D : Finset V) : Prop :=
  D.card = 4 ∧ ∀ u ∈ D, ∀ v, E.Adj u v ↔ v ∈ D ∧ u ≠ v

end Cubic.Edges
