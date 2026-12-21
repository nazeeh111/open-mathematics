import Direct.CompareOutput
import Direct.CompareMoment
import Direct.CompareEntropy
import Direct.CompareGrid
import Direct.CompareCost
import Direct.CompareStop

/-! Consumers of the comparison, order, boundary and masked recovery statements.
The last statement uses units of whole input words for the errors. -/

open Finset UniformBarrier Direct.Compare
open scoped Classical
noncomputable section
namespace CheckCompare

variable {I : Type} [DecidableEq I] [Fintype I]

theorem certificates (t : UniformBarrier.Tree I) (f : Labels I) (h : realizes t f) :
    (terms f).card ≤ t.leaves :=
  terms_bound h

theorem closings (f : Labels I) (K : Bool → ListOf I)
    (h : ∀ b, closed (phase f b) (K b)) (i j : I) (ord : wins f i j) :
    observed K i j :=
  true_kept h ord

theorem grid (f : Labels I) (K : Bool → ListOf I) (up : Monotone f)
    (h : ∀ b, closed (phase f b) (K b))
    (J : Type) [Fintype J] [DecidableEq J] (L : J → Type) [∀ j, Fintype (L j)]
    (rows : ∀ j, L j → Mark I)
    (live : ∀ j r, (rows j r).sound f K)
    (apart : ∀ j r s, r ≠ s → disagree (rows j r) (rows j s))
    (t : UniformBarrier.Tree I) (real : realizes t f) :
    Fintype.card ((j : J) → L j) ≤ t.leaves^(Fintype.card J) := by
  obtain ⟨a,b⟩ := product_bound up h rows live apart real
  exact a.trans b

theorem swaps (f : Labels I) (K : Bool → ListOf I) (up : Monotone f)
    (order : I → ℕ) (noTies : Function.Injective order)
    (d : ℕ) (cap : limited f K order d) (L : Type) [Fintype L]
    (m : L → Mark I) (known : ∀ r, regular (m r) f K order)
    (a : ∀ u v, u ≠ v → disagree (m u) (m v))
    (t : UniformBarrier.Tree I) (h : realizes t f) : Fintype.card L ≤ 2^d * t.leaves :=
  sorted_bound up noTies cap m known a h

theorem stopping (f : Labels I) (up : Monotone f) (b : Bool)
    (V : Finset I) (j : I) (X : Finset I) :
    terminal f b V j X ↔ ends f b V j X :=
  stops up b V j X

theorem minimize (f : Labels I) (up : Monotone f) (K : Bool → ListOf I)
    (partialList : ∀ b, K b ⊆ full f b) (π σ : I → ℕ) (bound : ℕ)
    (done : ∀ j b X, ends f b (prefixSet π j) j X → generates (K b) X)
    (greedy : peels f K π) (goal : peaks f (full f) σ bound) :
    peaks f (full f) π bound :=
  exact_peak up partialList done greedy goal

theorem exclude (f : Labels I) (K : Bool → ListOf I) (V : Finset I)
    (nonempty : V.Nonempty) (π : I → ℕ) (q : ℕ)
    (many : ∀ i ∈ V, q < (bucket f K V i).card)
    (ok : ∀ b, K b ⊆ full f b) : ¬ peaks f (full f) π q :=
  obstruction nonempty many ok

theorem edge_count (f : Labels I) (t : UniformBarrier.Tree I) (h : realizes t f) (j : I)
    (S : Finset I) (above : ∀ i ∈ S, wins f i j) (missing : j ∉ S) :
    (univ.filter (edge t j)).card * 2^(S.card+1) ≤ t.leaves * 2^(Fintype.card I) :=
  edge_score h j S above missing

theorem opposed (t : UniformBarrier.Tree I) :
    (∑ p ∈ border t, 2^(swings t p.1 p.2).card) ≤
      (locations t false).card * (locations t true).card * 2^(Fintype.card I) :=
  exponential t

theorem signal (f : Labels I) (t : UniformBarrier.Tree I) (h : realizes t f)
    (up : Monotone f) (j : I) (A : Pattern I) (free : ∀ b, (j,b) ∉ A) :
    2 * (∑ x, corr t j A x) = ((active t j A).card : ℤ) :=
  mean_identity h up j A free

omit [Fintype I] in
theorem mask (t : UniformBarrier.Tree I) (j : I) (A : Pattern I) (h : A ∈ prefixes j t) :
    ∃ B, isolates t j A B ∧ B.card + 1 ≤ uses j t :=
  isolator h

theorem prune (D : Family I) (down : downward D)
    (K : ℕ) (P : Pattern I) (t : UniformBarrier.Tree I) (ok : adequate D K P t) :
    ∃ u : UniformBarrier.Tree I, feasible D P u ∧ u.leaves ≤ t.leaves ∧
      2 * errors P t u + K ≤ t.leaves * K :=
  prune_to down t ok

theorem fit (D : Family I) (w : Weights I) (P : Pattern I)
    (b : ℕ) (t : UniformBarrier.Tree I) (ok : feasible D P t) (size : t.leaves ≤ b) :
    value w P (solve D w b P b) ≤ value w P t :=
  optimal_fit D w P b b t ok size le_rfl

theorem accepted (t : UniformBarrier.Tree I) (s k : ℕ)
    (free : feasible (fun _ => True) ∅ t) (size : t.leaves ≤ s)
    (times : ∀ j, uses j t ≤ k+1)
    (a : I → Pattern I → ℚ) (b : I → Pattern I → I × Bool → ℚ)
    (r cut : ℚ) (M h K : ℕ)
    (mass : sampleOK t k r a) (sides : ∀ j, closeTo t j r (b j))
    (pos : 0 < M) (margin : M + (Fintype.card I*2)*h ≤ K+1)
    (tol : 2*r < (h:ℚ)+1) (good : cut + r ≤ (K:ℚ)+1)
    (m : Input I → ℕ) (Z : ℕ) (check : uniformEvent t m s Z) :
    let result := solve (trial k M r cut a b) (costs t m) s ∅ s
    result.leaves ≤ s ∧
      2 * (∑ x, m x) * errors ∅ t result + (∑ x, m x) * K ≤
        (∑ x, m x) * (s*K) + 4*Z :=
  output t free size times a b mass sides pos margin tol good m check

#print axioms accepted
#print axioms grid
#print axioms minimize
#print axioms opposed

end CheckCompare
