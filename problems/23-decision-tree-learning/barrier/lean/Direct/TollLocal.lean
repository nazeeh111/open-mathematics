import Direct.CrownPort

/-! Capacity as a bound on payments at private intersections. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {J : Type} [DecidableEq J] {q : Fb J} {i : J} {A N : Finset J}
    {a : Finset J → ℕ} {t : ℕ}

def witnesses (q : Fb J) (x : Input J) (A : Finset J) : Prop :=
  (∀ j ∈ A, x j = true) ∧ ∀ y : Input J, (∀ j ∈ A, y j = true) → q y = true

def localCost (a : Finset J → ℕ) (A : Finset J) (w : J → ℕ) : Prop :=
  ∀ N j, A ∩ N = {j} → a N ≤ w j

/-- Negative certificates carry arbitrary prices. A positive input
has a certificate with a local price for each possible unique meeting. -/
def capacity (q : Fb J) (a : Finset J → ℕ) (t : ℕ) : Prop :=
  ∀ x, q x = true → ∃ A w, witnesses q x A ∧ localCost a A w ∧ ∑ j ∈ A, w j ≤ t

def down (a : Finset J → ℕ) (i : J) (A : Finset J) := a (insert i A)
def up (a : Finset J → ℕ) (i : J) (A : Finset J) := if i ∈ A then 0 else a A

theorem localCost.delete {w : J → ℕ} (h : localCost a A w) (i : J) :
    localCost (up a i) (A.erase i) w := by
  intro N j eq
  by_cases yes : i ∈ N
  · simp [up,yes]
  rw [up,if_neg yes]
  have e : A ∩ N = A.erase i ∩ N := by
    ext z
    by_cases o : z = i <;> simp [o,yes]
  exact h N j (e.trans eq)

theorem witnesses.required {x : Input J}
    (h : witnesses q x A) (e : atBit q i false = Crown.flat false) :
    i ∈ A := by
  by_contra out
  have t : atBit q i false x = true := by
    apply h.2
    intro j hj
    have jn : j ≠ i := by rintro rfl;exact out hj
    simp [Crown.pin,jn,h.1 j hj]
  rw [e] at t
  contradiction

theorem witnesses.limit {x : Input J} {b : Bool}
    (h : witnesses q (Crown.pin x i b) A) :
    witnesses (atBit q i b) x (A.erase i) := by
  constructor
  · intro j hj
    obtain ⟨ne,inA⟩ := mem_erase.mp hj
    simpa [Crown.pin,ne] using h.1 j inA
  intro y hy
  apply h.2
  intro j hj
  by_cases eq : j = i
  · subst j
    simpa [Crown.pin] using h.1 i hj
  simp [Crown.pin,eq,hy j (mem_erase.mpr ⟨eq,hj⟩)]

end Direct.Toll
