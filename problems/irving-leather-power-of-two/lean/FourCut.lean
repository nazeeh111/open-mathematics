import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace IrvingLeather.FourCut

open scoped BigOperators

abbrev Mask := Finset (Fin 4)

/-- Inclusion incidence of an exact support in an allowed set of units. -/
def containsMask (D T : Mask) : ℕ := if D ⊆ T then 1 else 0

def nonemptyCount (f : Mask → ℕ) (T : Mask) : ℕ :=
  ∑ D, containsMask D T * f D

def cumulative (f : Mask → ℕ) (T : Mask) : ℕ := 1 + nonemptyCount f T

def bySize (j : ℕ) (f : Mask → ℕ) : ℕ := ∑ D, if D.card = j then f D else 0

def side (f : Mask → ℕ) : ℕ := (∑ D, f D) + 3 * bySize 2 f + bySize 3 f

def mixed (l r : Mask → ℕ) : ℕ :=
  ∑ D, if D.card = 2 then l D * r Dᶜ else 0

def feasible (f : Mask → ℕ) : Prop := ∀ D, D.card < 2 → f D = 0

/-- Each entry of the two cut incidence matrices is a zero or a one.
These finite identities count compatible selections of marked swaps. -/
private theorem incidences : ∀ D : Mask,
    (∑ T : Mask, containsMask D T) = 2 ^ (4 - D.card) ∧
    (∑ T : Mask, containsMask D Tᶜ) = 2 ^ (4 - D.card) := by decide

private theorem overlaps : ∀ D E : Mask, 2 ≤ D.card → 2 ≤ E.card →
    (∑ T : Mask, containsMask D Tᶜ * containsMask E T) =
      if D.card = 2 ∧ E = Dᶜ then 1 else 0 := by decide

private theorem sizeCases : ∀ D : Mask, D.card < 2 ∨ D.card = 2 ∨ D.card = 3 ∨ D.card = 4 := by decide

private theorem weighted (f : Mask → ℕ) (ok : feasible f) :
    (∑ D : Mask, 2 ^ (4 - D.card) * f D) = side f := by
  unfold side bySize
  rw [Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro D _
  rcases sizeCases D with small | two | three | four
  · simp [ok D small]
  · simp [two]
    omega
  · simp [three]
    omega
  · simp [four]

private theorem linear (f : Mask → ℕ) (q : Mask → Mask)
    (count : ∀ D, (∑ T, containsMask D (q T)) = 2 ^ (4 - D.card))
    (ok : feasible f) : (∑ T, nonemptyCount f (q T)) = side f := by
  unfold nonemptyCount
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, count]
  exact weighted f ok

private theorem cross (l r : Mask → ℕ) (hl : feasible l) (hr : feasible r) :
    (∑ T : Mask, nonemptyCount l Tᶜ * nonemptyCount r T) = mixed l r := by
  have expand (T : Mask) :
      nonemptyCount l Tᶜ * nonemptyCount r T =
      ∑ D, ∑ E, (containsMask D Tᶜ * containsMask E T) * (l D * r E) := by
    unfold nonemptyCount
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro D _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E _
    ring
  have coeff (D E : Mask) :
      (∑ T : Mask, containsMask D Tᶜ * containsMask E T) * (l D * r E) =
      if D.card = 2 ∧ E = Dᶜ then l D * r E else 0 := by
    by_cases lowD : D.card < 2
    · simp [hl D lowD]
    by_cases lowE : E.card < 2
    · simp [hr E lowE]
    rw [overlaps D E (by omega) (by omega)]
    split_ifs <;> simp
  simp_rw [expand]
  rw [Finset.sum_comm]
  unfold mixed
  apply Finset.sum_congr rfl
  intro D _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, coeff]
  by_cases two : D.card = 2 <;> simp [two]

/-- The exact four-swap identity. The empty ideal is counted once on each
side. The two input functions count nonempty ideals of each exact support. -/
theorem cutIdentity (l r : Mask → ℕ) (hl : feasible l) (hr : feasible r) :
    (∑ T : Mask, cumulative l Tᶜ * cumulative r T) =
      16 + side l + side r + mixed l r := by
  have expand (T : Mask) : cumulative l Tᶜ * cumulative r T =
      1 + nonemptyCount l Tᶜ + nonemptyCount r T + nonemptyCount l Tᶜ * nonemptyCount r T := by
    unfold cumulative
    ring
  simp_rw [expand, Finset.sum_add_distrib]
  rw [linear l (fun T => Tᶜ) (fun D => (incidences D).2) hl,
      linear r (fun T => T) (fun D => (incidences D).1) hr, cross l r hl hr]
  have base : (∑ _ : Mask, (1 : ℕ)) = 16 := by decide
  rw [base]

/-- An injective encoding of global ideals by a cut and local indices turns
the exact identity into the required cardinality upper bound. -/
theorem cutUpper {G : Type*} [Fintype G] (l r : Mask → ℕ) (hl : feasible l) (hr : feasible r)
    (encode : G ↪ (Σ T : Mask, Fin (cumulative l Tᶜ) × Fin (cumulative r T))) :
    Fintype.card G ≤ 16 + side l + side r + mixed l r := by
  calc
    Fintype.card G ≤ Fintype.card (Σ T : Mask, Fin (cumulative l Tᶜ) × Fin (cumulative r T)) :=
      Fintype.card_le_of_injective encode encode.injective
    _ = ∑ T : Mask, cumulative l Tᶜ * cumulative r T := by
      simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    _ = _ := cutIdentity l r hl hr

/-- A nontrivial exchange supported on two marked men must take the
other man's current partner. Excluding this directed transfer already rules
out any first exchange entirely inside that unit. -/
theorem noSingletonExchange {M : Type*} (p : Equiv.Perm M) (a b : M)
    (support : ∀ x, p x ≠ x → x = a ∨ x = b) (forbid : p a ≠ b) :
    ∀ x, p x = x := by
  classical
  have alternatives (x : M) (move : p x ≠ x) : p x = a ∨ p x = b :=
    support (p x) (fun eq => move (p.injective eq))
  have fixed : p a = a := by
    by_contra move
    exact (alternatives a move).elim move forbid
  intro x
  by_contra move
  rcases support x move with xa | xb
  · subst x
    exact move fixed
  · subst x
    rcases alternatives b move with eq | eq
    · have ab := p.injective (eq.trans fixed.symm)
      exact move (eq.trans ab.symm)
    · exact move eq

#print axioms noSingletonExchange
#print axioms cutUpper
#print axioms cutIdentity

end IrvingLeather.FourCut
