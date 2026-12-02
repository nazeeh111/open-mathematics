/-
The model below is adapted from The Formal Conjectures Authors (2026),
FormalConjecturesForMathlib/Combinatorics/StableMarriage.lean and
FormalConjectures/Paper/IrvingLeatherStableMatchings.lean, Apache-2.0.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace StableMarriage

structure Profile (n : ℕ) where
  manRank : Fin n → Equiv.Perm (Fin n)
  womanRank : Fin n → Equiv.Perm (Fin n)
  deriving Inhabited

instance {n : ℕ} : Fintype (Profile n) :=
  Fintype.ofEquiv
    ((Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n)))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.manRank, p.womanRank)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

abbrev Matching (n : ℕ) := Equiv.Perm (Fin n)

def IsBlockingPair {n : ℕ} (p : Profile n) (μ : Matching n) (m w : Fin n) : Prop :=
  μ m ≠ w ∧ p.manRank m w < p.manRank m (μ m) ∧ p.womanRank w m < p.womanRank w (μ.symm w)

def IsStable {n : ℕ} (p : Profile n) (μ : Matching n) : Prop :=
  ∀ m w, ¬ IsBlockingPair p μ m w

noncomputable def numStableMatchings {n : ℕ} (p : Profile n) : ℕ := by
  classical
  exact Fintype.card {μ : Matching n // IsStable p μ}

end StableMarriage

namespace IrvingLeather

noncomputable def maxStableMatchings (n : ℕ) : ℕ :=
  Finset.univ.sup (fun p : StableMarriage.Profile n ↦ StableMarriage.numStableMatchings p)

def irvingLeatherCount : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => 3 * irvingLeatherCount (k + 1) ^ 2 - 2 * irvingLeatherCount k ^ 4

end IrvingLeather

namespace IrvingLeather.SmallCases

open StableMarriage

theorem factorial_upper (n : ℕ) : maxStableMatchings n ≤ n.factorial := by
  classical
  apply Finset.sup_le
  intro p _
  calc
    numStableMatchings p ≤ Fintype.card (Matching n) := Fintype.card_subtype_le _
    _ = n.factorial := by simp [Matching, Fintype.card_perm]

theorem profile_lower {n : ℕ} (p : Profile n) : numStableMatchings p ≤ maxStableMatchings n :=
  Finset.le_sup (f := numStableMatchings) (Finset.mem_univ p)

/-- A finite family of distinct stable matchings on one profile certifies a lower bound. -/
theorem certificate_lower {n : ℕ} (p : Profile n) (s : Finset (Matching n))
    (hs : ∀ μ ∈ s, IsStable p μ) : s.card ≤ maxStableMatchings n := by
  classical
  calc
    s.card = Fintype.card ↥s := (Fintype.card_coe _).symm
    _ ≤ numStableMatchings p := Fintype.card_le_of_injective
      (fun μ : ↥s => (⟨μ.val, hs μ.val μ.property⟩ : {μ : Matching n // IsStable p μ}))
      (fun _ _ h => Subtype.ext (congrArg (fun x : {μ : Matching n // IsStable p μ} => x.val) h))
    _ ≤ maxStableMatchings n := Finset.le_sup (f := numStableMatchings) (Finset.mem_univ p)

theorem case_zero : maxStableMatchings (2 ^ 0) = irvingLeatherCount 0 := by
  change maxStableMatchings 1 = 1
  apply Nat.le_antisymm (factorial_upper 1)
  have lower := certificate_lower (default : Profile 1) {Equiv.refl _} (by
    intro μ _ m w h
    exact h.1 (Subsingleton.elim _ _))
  simpa using lower

private def flip : Matching 2 := Equiv.swap 0 1

private def twoProfile : Profile 2 :=
  ⟨fun m => if m = 0 then Equiv.refl _ else flip,
   fun w => if w = 0 then flip else Equiv.refl _⟩

theorem case_one : maxStableMatchings (2 ^ 1) = irvingLeatherCount 1 := by
  change maxStableMatchings 2 = 2
  apply Nat.le_antisymm (factorial_upper 2)
  have stableId : IsStable twoProfile (Equiv.refl _) := by
    intro m w
    fin_cases m <;> fin_cases w <;> unfold IsBlockingPair <;> decide
  have stableFlip : IsStable twoProfile flip := by
    intro m w
    fin_cases m <;> fin_cases w <;> unfold IsBlockingPair <;> decide
  classical
  have ne : Equiv.refl (Fin 2) ≠ flip := by
    intro e
    have h := congrArg (fun f : Matching 2 => f 0) e
    simp [flip] at h
  have lower := certificate_lower twoProfile {Equiv.refl _, flip} (by
    intro μ h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact stableId
    · exact stableFlip)
  simpa [ne] using lower

private def xorRank : Fin 4 → Matching 4 := ![
    Equiv.refl _,
    (Equiv.swap 0 1).trans (Equiv.swap 2 3),
    (Equiv.swap 0 2).trans (Equiv.swap 1 3),
    (Equiv.swap 0 3).trans (Equiv.swap 1 2)]

private def family : Fin 10 → Matching 4 := ![
    Equiv.refl _,
    (Equiv.swap 2 3),
    (Equiv.swap 0 1),
    (Equiv.swap 0 1).trans (Equiv.swap 2 3),
    ((Equiv.swap 0 1).trans (Equiv.swap 0 3)).trans (Equiv.swap 2 0),
    ((Equiv.swap 0 2).trans (Equiv.swap 1 0)).trans (Equiv.swap 1 3),
    (Equiv.swap 0 2).trans (Equiv.swap 1 3),
    ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 0 1),
    ((Equiv.swap 0 3).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 0),
    (Equiv.swap 0 3).trans (Equiv.swap 1 2)]

private def fourProfile : Profile 4 :=
  ⟨xorRank, fun w => xorRank (3 - w)⟩

/-- Ten distinct stable bijections on the order-four XOR profile. -/
theorem four_lower : irvingLeatherCount 2 ≤ maxStableMatchings (2 ^ 2) := by
  change 10 ≤ maxStableMatchings 4
  have hs : ∀ i, IsStable fourProfile (family i) := by
    unfold IsStable IsBlockingPair
    decide
  have distinct : ∀ i j, (∀ m, family i m = family j m) → i = j := by
    intro i
    fin_cases i <;> decide
  classical
  calc
    10 = Fintype.card (Fin 10) := (Fintype.card_fin _).symm
    _ ≤ numStableMatchings fourProfile := Fintype.card_le_of_injective
      (fun i : Fin 10 => (⟨family i, hs i⟩ : {μ : Matching 4 // IsStable fourProfile μ}))
      (fun i j h => distinct i j (fun m =>
        congrArg (fun x : {μ : Matching 4 // IsStable fourProfile μ} => x.val m) h))
    _ ≤ maxStableMatchings 4 := profile_lower fourProfile

#print axioms four_lower

#print axioms factorial_upper
#print axioms certificate_lower
#print axioms case_zero
#print axioms case_one

end IrvingLeather.SmallCases
