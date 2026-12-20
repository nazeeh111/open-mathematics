import Orbit
import Shift
import Excess
import Witnesses

/-! Expected statements in the original conventions, checked as consumers. -/
open Balance
open Balance.RowSymmetry

example {N : ℕ} {L : Fin N → Fin N → Fin N} (lat : IsLatin L)
    (hn : N % 3 = 1)
    (eq : (layoutOf lat).imbalance = 4*(N : ℚ)*(N-1)/9)
    (s : Fin N) {m : ℕ} (r : Fin m ↪ Fin N)
    (act : TransitiveOn (fun i j : Fin m =>
       ∑ t ∈ Finset.univ.erase s, |(((layoutOf lat).pos (r i) t).val : ℤ) -
                                     ((layoutOf lat).pos (r j) t).val|)) :
    m ≤ 4 := by
  simpa using after_one (layoutOf lat) hn eq s r act

open Balance.Extension

example {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (F : G → ℤ) (s T : Equiv.Perm G) (b : ℤ) (he : ∀ i, T i = i*s i)
    (h : G) (hne : h ≠ 1) :
    ∑ i, dist F s b i (h*i) =
      (Fintype.card G - 2 : ℤ)*(∑ r, |F r - F (h*r)|) +
      2*(∑ r, |F r-b|) + ∑ i, |F (T i) - F (T (h*i))| :=
  orbit_total F s b T he h hne

#print axioms Layout.lower
#print axioms Layout.equality
#print axioms Layout.long_degree
#print axioms Layout.exact_excess
#print axioms Cyclic.sound
#print axioms through85
#print axioms order97
#print axioms rank_bound
#print axioms after_one
#print axioms clip_identity
#print axioms clip_nonnegative
#print axioms upper_gap
#print axioms crossing
#print axioms replace
#print axioms orbit_pair
#print axioms inverse_shift
#print axioms orbit_total
#print axioms Order88.all_tests
#print axioms Order88.at_rank
#print axioms Order88.penalty
#print axioms Order88.final_value
#print axioms Order88.conditional_bound
