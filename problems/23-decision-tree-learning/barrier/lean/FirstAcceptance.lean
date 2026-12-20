import Direct.FirstMinor
import Direct.FirstAlgebra
import Direct.FirstFill
import Direct.FirstDecoder

/-! Independent statement check for the first-match distribution and
the finite part of the single-path decoding bound. -/

open Finset Direct.First
open scoped Classical
noncomputable section
namespace CheckFirst

variable {n d m k r b q Q j L : ℕ} {U : Type} [Fintype U] {x : U → Point n}

theorem dimensions (n d m : ℕ) :
    Fintype.card (Columns n d m) =
      ∑ h ∈ range m, if h = 0 then volume n d else (n-bits h).choose d :=
  columns_count n d m

theorem signed (distinct : Function.Injective x) (o : Order x d)
    (J : Finset ℕ) (bound : m ≤ 2^n) :
    ∑ i ∈ J, min (region o i).card m ≤ limit n d m :=
  Direct.First.cap distinct o J bound

theorem polynomial (distinct : Function.Injective x)
    (o : Direct.First.Algebra.Sweep x d) (J : Finset ℕ) (bound : m ≤ 2^n) :
    ∑ i ∈ J, min (Direct.First.Algebra.cell o i).card m ≤ limit n d m :=
  Direct.First.Algebra.cap distinct o J bound

theorem simultaneous (bound : m ≤ 2^n) :
    capped (Scan.list n d) (names (Scan.list n d)) m = limit n d m :=
  exact_cap d bound

theorem top (o : Full n d) (J : Finset ℕ)
    (sub : J ⊆ names (Scan.list n d)) (cost : J.card ≤ k) :
    ∃ T ⊆ names o, T.card ≤ k ∧ covered (Scan.list n d) J ≤ covered o T :=
  majorization o J sub cost

theorem vacancies (o : Full n d) (V : Finset (Point n))
    (h : Fill.fits o V m) (bound : m ≤ 2^n) :
    V.card ≤ limit n d m :=
  Fill.upper o bound V h

theorem sharp (bound : m ≤ 2^n) :
    ∃ V, Fill.fits (Scan.list n d) V m ∧ V.card = limit n d m :=
  Fill.attained d bound

theorem subfamily {I : Type} (Y : Finset I) (B : I → Point n)
    (w : ∀ i ∈ Y, (B i).card ≤ d) (b : Rules.Budget n d k r) :
    ∃ W ⊆ Y, W.card ≤ k ∧ (univ.filter (Rules.missed Y W B)).card ≤ r :=
  Rules.compress Y B w b

open Direct.First.Product
variable {p α β : ℚ}

theorem loss (A B : Point n) (F : Point n → Prop) :
    (1/2 : ℚ)^A.card * chance (1/2) univ
      (fun T => B \ A ⊆ T ∧ F (A ∪ T)) ≤
    (1/2 : ℚ)^B.card * density B F :=
  charge A B F

theorem reduce_bias (lo : 0 ≤ p) (hi : p ≤ 1) (s : 1/2 ≤ (1-p)^j)
    (S : Point n) {E : Point n → Prop} (down : Down E) :
    chance (1/2) S E ≤ (chance p S E)^j :=
  thin lo hi s S down

theorem obstruction (X : Finset (Word q Q)) (A : Word q Q → Point n)
    (C : Word q Q → Fin q → Finset (Fin Q)) (F : Word q Q → Fin q → Point n → Prop)
    (lo : 0 ≤ p) (hi : p ≤ 1) (mass : 1/2 ≤ (1-p)^j) (jp : 0 < j)
    (size : ∀ u ∈ X, ∀ i, (C u i).card ≤ L)
    (len : ∀ u ∈ X, (A u).card ≤ d)
    (signal : ∀ u ∈ X, ∀ i, α ≤ density (A u) (F u i))
    (budget : Rules.Budget n d k r) (err : 0 ≤ β)
    (leak : ∀ u ∈ X, ∀ i, ∀ y ∈ X, y i ∉ C u i →
      (1/2 : ℚ)^(A y).card * density (A y) (F u i) ≤ (1/2 : ℚ)^(A u).card * β)
    (safe : 0 ≤ α - (1/2 : ℚ)^n*r - k*β) :
    (X.card : ℚ)^j * ((p^d)^j * (α - (1/2 : ℚ)^n*r - k*β)^q) ≤ ((L : ℚ)^q)^j :=
  tolerant X A C F lo hi mass jp size len signal budget err leak safe

theorem intervals {K : Type} [Field K] (a b : ℕ) (w : ℕ → K) (le : a ≤ b)
    (vanish : ∀ s, s < b-a →
       Minor.row (fun i => (-1:K)^Minor.digitCount i) s a b w = 0) :
    ∀ i, a ≤ i → i < b → w i = 0 :=
  Minor.signed_interval a b w le vanish

#print axioms intervals
#print axioms dimensions
#print axioms signed
#print axioms polynomial
#print axioms simultaneous
#print axioms top
#print axioms vacancies
#print axioms sharp
#print axioms subfamily
#print axioms loss
#print axioms reduce_bias
#print axioms obstruction
#print axioms Direct.First.Product.clean
#print axioms Direct.First.Product.leak_of_error
end CheckFirst
