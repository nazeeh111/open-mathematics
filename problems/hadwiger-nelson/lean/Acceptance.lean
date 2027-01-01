import DiscreteCurvature
import Darts
import Sharp
import Examples
import Classification
import Sheets
import Triangular
import FiniteWitness
import Proportions
import PathCut
import Slots
import Patches
import Residue
open PlaneSix
example (v w : Fin 6 → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (sv : ∑ i, v i = 1) (sw : ∑ i, w i = 1) :
    (∑ i, (v i)^2) ≤ 1/2 + 2 * (∑ i, (v i + 2 * w i - 1/2)^2) :=
  proposed ⟨hv, sv⟩ ⟨hw, sw⟩

example (v w : Fin 6 → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (sv : ∑ i, v i = 1) (sw : ∑ i, w i = 1) :
    3 ≤ (∑ i, v i ^ 2) + 10 * (∑ i, v i * w i) + 10 * (∑ i, w i ^ 2) :=
  pair_bound ⟨hv, sv⟩ ⟨hw, sw⟩

example : ¬ (∀ v w : Fin 6 → ℝ, Law v → Law w →
    ∑ i, v i ^ 2 ≤ 1/2 + (8/5) * ∑ i, (v i + 2 * w i - 1/2)^2) := by
  intro h
  have bad := optimal (8/5) h
  norm_num at bad

#print axioms PlaneSix.sharp
#print axioms PlaneSix.optimal
#print axioms PlaneSix.proposed
#print axioms PlaneSix.pair_bound
#print axioms PlaneSix.path_scalar

open PlaneSix.Slots in
example (w h : ℝ) (hw₀ : 9/10 ≤ w) (hw₁ : w ≤ 1)
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 4331/10000) (gap : 484/1000 ≤ w-h)
    (f : ℝ → ℝ → ℤ) (hf : prescribed w h f) :
    ∃ x y u v : ℝ, inside x y ∧ inside u v ∧
      (u-x)^2 + (v-y)^2 = 1 ∧ f x y = f u v :=
  forced ⟨hw₀,hw₁,hh₀,hh₁,gap⟩ hf

#print axioms PlaneSix.Slots.forced


open PlaneSix.Patches in
example {E : Type*} [NormedAddCommGroup E] (V : Fin 6 → Set E)
    (op : ∀ i, IsOpen (V i)) (good : ∀ i, Avoids (V i))
    (disj : ∀ i j : Fin 6, ∀ z ∈ V i, z ∈ V j → i = j)
    (dense : Dense (⋃ i, V i)) :
    ∃ f : E → Fin 6, (∀ x, x ∈ closure (V (f x))) ∧
      (∀ x i, x ∈ V i → f x = i) ∧
      ∀ x y, dist x y = 1 → f x ≠ f y :=
  extend_patches V op good disj dense

#print axioms PlaneSix.Patches.extend_patches
#print axioms PlaneSix.Patches.open_closed_exclusion
#print axioms PlaneSix.Patches.straddle
#print axioms PlaneSix.Patches.bounded_component


open PlaneSix.Residue in
example : ∃ f : Set.range (pos 11 12) → Fin 5,
    ∀ u v : Set.range (pos 11 12),
      (v.val.1-u.val.1)^2+(v.val.2-u.val.2)^2=1 → f u ≠ f v :=
  realEleven

open PlaneSix.Residue in
example : ∃ f : Set.range (pos 5 42) → Fin 5,
    ∀ u v : Set.range (pos 5 42),
      (v.val.1-u.val.1)^2+(v.val.2-u.val.2)^2=1 → f u ≠ f v :=
  realFive

#print axioms PlaneSix.Residue.realEleven
#print axioms PlaneSix.Residue.realFive
#print axioms PlaneSix.Residue.from_congruences

example : ∃ c : ℝ × ℝ → Fin 7, ∀ x y : ℝ × ℝ,
    (x.1-y.1)^2+(x.2-y.2)^2=1 → c x ≠ c y :=
  Triangular.seven

example (R : (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (h : ∀ c : ℝ × ℝ → Fin 6, ∃ x y, R x y ∧ c x = c y) :
    ∃ V : Finset (ℝ × ℝ), ∀ c : (↥V) → Fin 6,
      ∃ x y : (↥V), R x.val y.val ∧ c x = c y :=
  finite_witness R (by decide : 0 < 6) h

#print axioms PlaneSix.Triangular.cover
#print axioms PlaneSix.Triangular.proper
#print axioms PlaneSix.Triangular.seven
#print axioms PlaneSix.finite_witness

open Function in
example {D : Type*} (r s : D → D) (hr : ∀ i, r^[10] i = i)
    (hs : Involutive s) (ht : ∀ i, (r ∘ s)^[3] i = i)
    (sep : ∀ i, r^[5] i = i ∨ r^[5] (s i) = s i) (a : D) :
    ∃ V : Finset D, V.card ≤ 420 ∧ ∀ b,
      b ∈ V ↔ Relation.ReflTransGen (fun x y => y = r x ∨ y = s x) a b :=
  Darts.orbit_bound r s hr hs ht sep a

#print axioms PlaneSix.DiscreteCurvature.Triangulation.Height.depth
#print axioms PlaneSix.Darts.euler
#print axioms PlaneSix.Darts.orbit_bound
#print axioms PlaneSix.Darts.divides_sheet_count
#print axioms PlaneSix.Darts.size_gap
#print axioms PlaneSix.Sharp.sharp
#print axioms PlaneSix.Examples.all_attained

open PlaneSix.Darts Function in
example {α : Type*} (r s : α → α) (hr : ∀ x, r^[10] x=x)
    (hs : Involutive s) (ht : ∀ x, (r ∘ s)^[3] x=x)
    (hn : ∀ x, r^[5] x=x ∨ r^[5] (s x)=s x) (x : α) :
    ∃ V : Finset α, V.card ∈ PlaneSix.Examples.sizes ∧ ∀ y,
      y ∈ V ↔ Relation.ReflTransGen (fun a b => b=r a ∨ b=s a) x y :=
  orbit_size r s hr hs ht hn x

example (n : ℕ) : PlaneSix.Examples.Realized n ↔ n ∈ PlaneSix.Examples.sizes :=
  PlaneSix.Darts.classification n

#print axioms PlaneSix.Darts.integral_curvature
#print axioms PlaneSix.Darts.sheet_degree
#print axioms PlaneSix.Darts.integer_sieve
#print axioms PlaneSix.Darts.exclude40
#print axioms PlaneSix.Darts.exclude48
#print axioms PlaneSix.Darts.classification
#print axioms PlaneSix.Darts.orbit_size
