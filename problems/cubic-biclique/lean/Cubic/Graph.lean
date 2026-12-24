import Cubic.BicBasic

/-!
A labelled graph is given by one ordered representative of each unordered edge.
There is no restriction on which orientation is chosen. Removing incident edges
keeps the vertex type fixed, so isolated vertices retain their mass.
-/
noncomputable section
namespace Cubic
open Finset

abbrev Edges (V : Type*) := Finset (V × V)

namespace Edges
variable {V : Type*} [DecidableEq V]

def Simple (E : Edges V) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2 ∧ (e.2,e.1) ∉ E

def Adj (E : Edges V) (u v : V) : Prop := (u,v) ∈ E ∨ (v,u) ∈ E

noncomputable instance instDecAdj (E : Edges V) (u v : V) : Decidable (E.Adj u v) := by
  unfold Adj
  infer_instance

noncomputable def inc (E : Edges V) (u : V) : Edges V := E.filter fun e => e.1 = u ∨ e.2 = u

noncomputable def deg (E : Edges V) (u : V) : ℕ := (E.inc u).card

noncomputable def other (u : V) (e : V × V) : V := if e.1 = u then e.2 else e.1

noncomputable def drop (E : Edges V) (u : V) : Edges V := E.filter fun e => e.1 ≠ u ∧ e.2 ≠ u

def Tri (E : Edges V) (u : V) : Prop :=
  ∃ v w, E.Adj u v ∧ E.Adj u w ∧ E.Adj v w

def CubicGraph (E : Edges V) : Prop := ∀ u, E.deg u = 3

end Edges
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]

/-- Weighted partition function, counting isolated vertices as usual. -/
noncomputable def part (E : Edges V) (W : Matrix S S ℝ) (m : V → S → ℝ) : ℝ :=
  ∑ f : V → S, (∏ v, m v (f v)) * ∏ e ∈ E, W (f e.1) (f e.2)

/-- Partition function with counting measure. -/
noncomputable def Z (E : Edges V) (W : Matrix S S ℝ) : ℝ := part E W (fun _ _ => 1)

/-- Fix the spin at w, then leave an isolated vertex of unit mass. -/
noncomputable def after (E : Edges V) (W : Matrix S S ℝ) (μ : S → ℝ) (m : V → S → ℝ) (w : V)
    (x : S) (v : V) : S → ℝ :=
  if v = w then μ else if E.Adj w v then tilt W (m v) x else m v

end Cubic
