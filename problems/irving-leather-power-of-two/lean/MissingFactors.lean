import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace IrvingLeather.MissingFactors

open scoped BigOperators

abbrev UnitId := Fin 4
abbrev Person := UnitId × Fin 2

/-- The six unordered bins, indexed by their endpoints. -/
structure Bins where
  e01 : ℕ
  e02 : ℕ
  e03 : ℕ
  e12 : ℕ
  e13 : ℕ
  e23 : ℕ

namespace Bins

def degree (b : Bins) : UnitId → ℕ
  | 0 => b.e01 + b.e02 + b.e03
  | 1 => b.e01 + b.e12 + b.e13
  | 2 => b.e02 + b.e12 + b.e23
  | 3 => b.e03 + b.e13 + b.e23

/-- Number of edges wholly inside the triple omitting this unit. -/
def triple (b : Bins) : UnitId → ℕ
  | 0 => b.e12 + b.e13 + b.e23
  | 1 => b.e02 + b.e03 + b.e23
  | 2 => b.e01 + b.e03 + b.e13
  | 3 => b.e01 + b.e02 + b.e12

theorem opposite (b : Bins) (d : ℕ) (deg : ∀ i, b.degree i = d) :
    b.e01 = b.e23 ∧ b.e02 = b.e13 ∧ b.e03 = b.e12 ∧ b.e01 + b.e02 + b.e03 = d := by
  have h0 : b.e01 + b.e02 + b.e03 = d := deg 0
  have h1 : b.e01 + b.e12 + b.e13 = d := deg 1
  have h2 : b.e02 + b.e12 + b.e23 = d := deg 2
  have h3 : b.e03 + b.e13 + b.e23 = d := deg 3
  omega

theorem tripleCount (b : Bins) (d : ℕ) (deg : ∀ i, b.degree i = d) (i : UnitId) :
    b.triple i = d := by
  obtain ⟨h1,h2,h3,total⟩ := b.opposite d deg
  fin_cases i <;> simp only [triple] <;> omega

def room (k : Bins) : ℕ :=
  (8 - max k.e01 k.e23) + (8 - max k.e02 k.e13) + (8 - max k.e03 k.e12)

def compatible (b k : Bins) : Prop :=
  b.e01 + k.e01 ≤ 8 ∧ b.e02 + k.e02 ≤ 8 ∧ b.e03 + k.e03 ≤ 8 ∧
    b.e12 + k.e12 ≤ 8 ∧ b.e13 + k.e13 ≤ 8 ∧ b.e23 + k.e23 ≤ 8

theorem roomBound (b k : Bins) (d : ℕ) (deg : ∀ i, b.degree i = d)
    (ok : b.compatible k) : d ≤ k.room := by
  obtain ⟨h1,h2,h3,total⟩ := b.opposite d deg
  obtain ⟨a,c,e,f,g,h⟩ := ok
  have bound (n x y : ℕ) (hx : n+x ≤ 8) (hy : n+y ≤ 8) : n ≤ 8-max x y := by
    rcases le_total x y with le | le
    · rw [max_eq_right le]
      omega
    · rw [max_eq_left le]
      omega
  unfold room
  have p := bound b.e01 k.e01 k.e23 a (by omega)
  have q := bound b.e02 k.e02 k.e13 c (by omega)
  have r := bound b.e03 k.e03 k.e12 e (by omega)
  omega

/-- The room test is exact for abstract nonnegative bin counts once any
individual required cost above eight has been rejected. -/
theorem roomExact (k : Bins) (d : ℕ) (valid : k.e01 ≤ 8 ∧ k.e02 ≤ 8 ∧ k.e03 ≤ 8 ∧
    k.e12 ≤ 8 ∧ k.e13 ≤ 8 ∧ k.e23 ≤ 8) :
    (∃ b : Bins, (∀ i, b.degree i = d) ∧ b.compatible k) ↔ d ≤ k.room := by
  constructor
  · rintro ⟨b,h,ok⟩
    exact roomBound b k d h ok
  · intro total
    obtain ⟨h01,h02,h03,h12,h13,h23⟩ := valid
    let u := 8 - max k.e01 k.e23
    let v := 8 - max k.e02 k.e13
    let w := 8 - max k.e03 k.e12
    change d ≤ u+v+w at total
    let x := min d u
    let y := min (d-x) v
    let z := d-x-y
    have hx : x ≤ u := min_le_right _ _
    have hy : y ≤ v := min_le_right _ _
    have hz : z ≤ w := by dsimp [x, y, z]; omega
    have sum : x+y+z=d := by dsimp [x,y,z]; omega
    refine ⟨⟨x,y,z,z,y,x⟩, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp only [degree] <;> omega
    · change x+k.e01 ≤ 8 ∧ y+k.e02 ≤ 8 ∧ z+k.e03 ≤ 8 ∧
        z+k.e12 ≤ 8 ∧ y+k.e13 ≤ 8 ∧ x+k.e23 ≤ 8
      dsimp [u,v,w] at hx hy hz
      omega

end Bins

/-- Count the directed edges of a perfect matching in unit cell (i,j). -/
def directed (p : Equiv.Perm Person) (i j : UnitId) : ℕ :=
  ∑ x : Person, if x.1 = i ∧ (p x).1 = j then 1 else 0

private theorem unitCard : ∀ i : UnitId, (∑ x : Person, if x.1 = i then 1 else 0) = 2 := by decide

private theorem rowCount (p : Equiv.Perm Person) (i : UnitId) :
    (∑ j, directed p i j) = 2 := by
  unfold directed
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : Person, if x.1 = i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x.1 = i <;> simp [hx, eq_comm]
    _ = 2 := unitCard i

private theorem columnCount (p : Equiv.Perm Person) (j : UnitId) :
    (∑ i, directed p i j) = 2 := by
  unfold directed
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : Person, if (p x).1 = j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : (p x).1 = j <;> simp [hx, eq_comm]
    _ = ∑ x : Person, if x.1 = j then 1 else 0 := Equiv.sum_comp p (fun x : Person => if x.1 = j then (1 : ℕ) else 0)
    _ = 2 := unitCard j

def flow {f : ℕ} (p : Fin f → Equiv.Perm Person) (i j : UnitId) : ℕ :=
  ∑ t, directed (p t) i j

def unordered (A : UnitId → UnitId → ℕ) : Bins :=
  ⟨A 0 1 + A 1 0, A 0 2 + A 2 0, A 0 3 + A 3 0,
   A 1 2 + A 2 1, A 1 3 + A 3 1, A 2 3 + A 3 2⟩

private theorem incidence (A : UnitId → UnitId → ℕ) (i : UnitId) :
    (unordered A).degree i + 2 * A i i = (∑ j, A i j) + ∑ j, A j i := by
  fin_cases i <;> simp [unordered, Bins.degree, Fin.sum_univ_succ] <;> ring

/-- Each perfect matching contributes four incidences at every unit if it
avoids all same-unit cells. Counts include multiplicity within a family. -/
theorem factorDegrees {f : ℕ} (p : Fin f → Equiv.Perm Person)
    (avoid : ∀ t x, (p t x).1 ≠ x.1) (i : UnitId) :
    (unordered (flow p)).degree i = 4 * f := by
  have out : (∑ j, flow p i j) = f * 2 := by
    unfold flow
    rw [Finset.sum_comm]
    simp_rw [rowCount]
    simp
  have recv : (∑ j, flow p j i) = f * 2 := by
    unfold flow
    rw [Finset.sum_comm]
    simp_rw [columnCount]
    simp
  have diag : flow p i i = 0 := by
    unfold flow directed
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro x _
    have h : ¬ (x.1 = i ∧ (p t x).1 = i) :=
      fun ⟨a,b⟩ => avoid t x (b.trans a.symm)
    simp [h]
  have h := incidence (flow p) i
  rw [diag, out, recv] at h
  omega

/-- The capacity and every triple restriction hold for the same family. -/
theorem factorBounds {f : ℕ} (p : Fin f → Equiv.Perm Person)
    (avoid : ∀ t x, (p t x).1 ≠ x.1) (k : Bins)
    (ok : (unordered (flow p)).compatible k) :
    4*f ≤ k.room ∧ ∀ i, (unordered (flow p)).triple i = 4*f := by
  exact ⟨Bins.roomBound _ _ _ (factorDegrees p avoid) ok,
    Bins.tripleCount _ _ (factorDegrees p avoid)⟩

#print axioms Bins.opposite
#print axioms Bins.tripleCount
#print axioms Bins.roomBound
#print axioms Bins.roomExact
#print axioms factorDegrees
#print axioms factorBounds

end IrvingLeather.MissingFactors
