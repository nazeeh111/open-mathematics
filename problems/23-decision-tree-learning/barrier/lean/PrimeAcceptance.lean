import Direct.PrimeLearn

/-!
An input pattern is represented by its support and its assignment,
filled with zero off the support. The returned list contains every
minimal positive certificate up to width w. This finite decoder carries
no running-time guarantee.
-/

open Finset
open scoped Classical
namespace CheckPrime

abbrev Points (n : ℕ) := Fin n → Bool
def size (n w : ℕ) := 2^w*(2*((1+(Nat.log 2 (2*n+1)+1)*w)*2^w)+1)

def minimal {n : ℕ} (f : Points n → Bool) (S : Finset (Fin n)) (x : Points n) :=
  (∀ y, (∀ i ∈ S, y i = x i) → f y = f x) ∧
    ∀ T ⊆ S, (∀ y, (∀ i ∈ T, y i = x i) → f y = f x) → S ⊆ T

def Statement (n w t : ℕ) : Prop :=
  ∃ (ask : Fin t → Points n)
    (out : (Fin t → Bool) → Finset (Finset (Fin n) × Points n)),
    (∀ r, (out r).card ≤ (2*w)^w ∧ ∀ p ∈ out r, p.1.card ≤ w) ∧
    ∀ (f : Points n → Bool) (m : ℕ)
      (S : Fin m → Finset (Fin n)) (v : Fin m → Points n),
      (∀ a, (S a).card ≤ w) →
      (∀ (x : Points n) a b, (∀ i ∈ S a, x i = v a i) →
        (∀ i ∈ S b, x i = v b i) → a = b) →
      (∀ x, f x = true ↔ ∃ a, ∀ i ∈ S a, x i = v a i) →
      (∀ x, f x = true ↔ ∃ p ∈ out (fun j => f (ask j)), ∀ i ∈ p.1, x i = p.2 i) ∧
      ∀ (T : Finset (Fin n)) (x : Points n),
        (T,fun j => if j ∈ T then x j else false) ∈ out (fun j => f (ask j)) ↔
          T.card ≤ w ∧ f x = true ∧ minimal f T x

theorem accepted (n w : ℕ) : Statement n w (size n w) := by
  have eq : size n w = Direct.Oracle.count (Fintype.card (Fin n)) w := by
    rw [Fintype.card_fin]
    rfl
  rw [eq]
  obtain ⟨z,D,bound,ok⟩ := Direct.Primes.learned (Fin n) w
  refine ⟨z,D,bound,?_⟩
  intro f m S v cap unique realises
  exact ok f (Direct.Oracle.narrow (P := S) (v := v) ⟨cap,unique,realises⟩)

/-- Binary degree is defined by successive one-bit differences. -/
theorem weighted (n a w m : ℕ) (f : Points n → Bool) (low : Direct.Oracle.Low a f)
    (T : Fin m → Finset (Fin n)) (x : Fin m → Points n)
    (small : ∀ i, (T i).card ≤ w)
    (isMinimal : ∀ i, minimal f (T i) (x i))
    (noCopies : ∀ i j, T i = T j → (∀ p ∈ T i, x i p = x j p) → i = j) :
    (∑ i : Fin m, (2*a)^(w-(T i).card)) ≤ (2*a)^w :=
  Direct.Primes.kraft (x := x) low (fun i _ j _ => noCopies i j)
    (fun i _ => isMinimal i) (fun i _ => small i)

#print axioms accepted
#print axioms weighted
#print axioms Direct.Primes.kraft
#print axioms Direct.Primes.search_size
#print axioms Direct.Primes.exact_patterns
#print axioms Direct.Primes.learned
end CheckPrime
