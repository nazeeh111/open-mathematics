import Direct.Inner
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finiteness

/-!
A parity measurement uses a list of independent binary gates and
positions. All character and sample cardinality identities are exact.
-/
open Finset Direct.Coding
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity

variable {N t R : ℕ}

abbrev Hom (m n : ℕ) := Word m →ₗ[Bit] Word n
abbrev Draw (N R : ℕ) := Fin R → Fin N × Bool

def sign (b : Bit) : ℤ := if b = 0 then 1 else -1

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  revert a b
  decide

theorem sign_sum {ι : Type} (S : Finset ι) (f : ι → Bit) :
    sign (∑ i ∈ S, f i) = ∏ i ∈ S, sign (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | @insert i T h ih => rw [sum_insert h,prod_insert h,sign_add,ih]

def gate (p : Fin N × Bool) : Word N →ₗ[Bit] Bit :=
  if p.2 then LinearMap.proj p.1 else 0

def sample (z : Draw N R) : Word N →ₗ[Bit] Bit := ∑ i, gate (z i)

def zeros (v : Word N) := univ.filter fun i => v i = 0

theorem gate_sum (v : Word N) :
    ∑ p : Fin N × Bool, sign (gate p v) = ((2*(zeros v).card : ℕ) : ℤ) := by
  rw [Fintype.sum_prod_type]
  have per : ∀ i : Fin N, (∑ b : Bool, sign (gate (i,b) v)) =
      if v i = 0 then (2 : ℤ) else 0 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases e : v i = 0 <;> simp [gate,sign,e]
  simp only [per]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp only [zeros,Nat.cast_mul,Nat.cast_ofNat,mul_comm]

theorem sample_sum (v : Word N) (R : ℕ) :
    ∑ z : Draw N R, sign (sample z v) = (((2*(zeros v).card)^R : ℕ) : ℤ) := by
  have id : ∀ z : Draw N R, sign (sample z v) = ∏ i, sign (gate (z i) v) := by
    intro z
    rw [sample,LinearMap.sum_apply,sign_sum]
  have moment := Fintype.prod_sum (fun (_ : Fin R) (p : Fin N × Bool) => sign (gate p v))
  rw [prod_const,card_univ,Fintype.card_fin,gate_sum] at moment
  simp only [id,Nat.cast_pow]
  exact moment.symm

theorem orthogonal (A : Word t →ₗ[Bit] Bit) :
    ∑ x, sign (A x) = if (∀ x, A x = 0) then ((2^t : ℕ) : ℤ) else 0 := by
  by_cases h : ∀ x, A x = 0
  · simp [h,sign,Word,Fintype.card_fun,Bit,ZMod.card]
  rw [if_neg h]
  obtain ⟨y,ne⟩ := not_forall.mp h
  have shift := Equiv.sum_comp (Equiv.addRight y) (fun x => sign (A x))
  have e : sign (A y) = -1 := if_neg ne
  simp only [Equiv.coe_addRight,map_add,sign_add,e,mul_neg_one,sum_neg_distrib] at shift
  omega

def blind (U : Hom t N) (R : ℕ) :=
  univ.filter fun z : Draw N R => ∀ x, sample z (U x) = 0

theorem character (U : Hom t N) (R : ℕ) :
    2^t * (blind U R).card = ∑ x : Word t, (2*(zeros (U x)).card)^R := by
  have h : ((2^t * (blind U R).card : ℕ) : ℤ) =
      ∑ z : Draw N R, ∑ x : Word t, sign (sample z (U x)) := by
    have per : ∀ z : Draw N R, (∑ x : Word t, sign (sample z (U x))) =
        if (∀ x, sample z (U x) = 0) then ((2^t : ℕ) : ℤ) else 0 :=
      fun z => orthogonal ((sample z).comp U)
    simp only [per]
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_mul]
    exact mul_comm _ _
  rw [sum_comm] at h
  simp only [sample_sum] at h
  exact Int.ofNat_inj.mp (by rw [Nat.cast_sum]; exact h)

end Direct.Parity
