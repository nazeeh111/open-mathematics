import Direct.PrimeSharp
import Direct.PrimeGrid

/-! Independent statements using iterated Boolean differences and
minimal forcing sets. Values off the specified sets are ignored. -/

open Finset
open scoped Classical
noncomputable section
namespace CheckWeight

abbrev Cube (I : Type) := I → Bool

def Stable {I : Type} (f : Cube I → Bool) (S : Finset I) (x : Cube I) :=
  ∀ y, (∀ i ∈ S, y i = x i) → f y = f x

def IsPrime {I : Type} (f : Cube I → Bool) (S : Finset I) (x : Cube I) :=
  Stable f S x ∧ ∀ T ⊂ S, ∃ y, (∀ i ∈ T, y i = x i) ∧ f y ≠ f x

def Degree {I : Type} [DecidableEq I] : ℕ → (Cube I → Bool) → Prop
  | 0, f => ∀ u v, f u = f v
  | a+1, f => ∀ i, Degree a (fun x => f x ^^ f (fun j => if j = i then !(x j) else x j))

open Direct.Primes

variable {I J : Type}

theorem low [DecidableEq I] (f : Cube I → Bool) (a : ℕ) :
    Degree a f ↔ Direct.Oracle.Low a f := by
  induction a generalizing f with
  | zero => rfl
  | succ a ih =>
    rw [Degree,Direct.Oracle.Low]
    exact forall_congr' fun i => ih (Direct.Oracle.diff f i)

theorem exact_prime (f : Cube I → Bool) (S : Finset I) (x : Cube I) :
    IsPrime f S x ↔ Prime f S x := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,?_⟩⟩
  · intro T sub mono
    by_contra no
    obtain ⟨y,agree,ne⟩ := h.2 T ⟨sub,no⟩
    exact ne (mono y agree)
  intro T proper
  by_contra! all
  exact proper.2 (h.2 _ proper.1 all)

theorem accepted [Fintype I] [DecidableEq I] {a : ℕ} (f : Cube I → Bool)
    (P : J → Finset I) (x : J → Cube I) (A : Finset J) (degree : Degree a f)
    (primes : ∀ j ∈ A, IsPrime f (P j) (x j))
    (unique : ∀ j ∈ A, ∀ k ∈ A, P j = P k → (∀ i ∈ P j, x j i = x k i) → j = k) :
    (∑ j ∈ A, (1/((a:ℝ)+2))^(P j).card) ≤ 1 ∧
    ∀ t : ℕ, (∀ j ∈ A, (P j).card ≤ t) → A.card ≤ (a+2)^t := by
  have v : Valid A P x f := ⟨unique,fun j h => (exact_prime _ _ _).mp (primes _ h)⟩
  exact ⟨weighted ((low _ _).mp degree) v,fun _ => count_sharp ((low _ _).mp degree) v⟩

theorem lower (a : ℕ) :
    ∃ (f : Cube (Fin a × Fin a) → Bool) (P : (Fin a → Fin a) → Finset (Fin a × Fin a)),
      Degree a f ∧ f (fun _ => false) = false ∧ Function.Injective P ∧
      (∀ u, (P u).card = a ∧ IsPrime f (P u) (fun _ => false)) ∧
      Fintype.card (Fin a → Fin a) = a^a := by
  refine ⟨Grid.witness a,Grid.mask,(low _ _).mpr (Grid.low_parity _),?_,?_,?_,?_⟩
  · exact Grid.steady (fun i => i) _ (fun _ _ => rfl)
  · exact fun u v h => (Grid.distinct a).1 u (mem_univ _) v (mem_univ _) h (fun _ _ => rfl)
  · exact fun y => ⟨Grid.size y,(exact_prime _ _ _).mpr (Grid.minimal y)⟩
  simp only [Fintype.card_fun,Fintype.card_fin]

#print axioms accepted
#print axioms lower
#print axioms Direct.Primes.sharp
#print axioms Direct.Primes.Price.prices
#print axioms Direct.Primes.Prices.covered
#print axioms Direct.Primes.zero_total
#print axioms Direct.Primes.Ledger.sum

end CheckWeight
