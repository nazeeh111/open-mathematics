import Witnesses
import Williams
import Rigidity
import Switches
import Estimate
import MixedClassification
import Order88
import Partition
import Splice
import Transport

/-! A downstream check on the actual square and on the scope of verification. -/

open Balance Finset
variable {n : ℕ}

example {L : Fin n → Fin n → Fin n} (latin : IsLatin L) (hn : n % 3 = 1) :
    let P := layoutOf latin
    ((P.triple : ℚ) / 3 = 4*(n : ℚ)*(n-1)/9 ↔ ∀ i j, i ≠ j →
      (∑ s, |((P.pos i s).val : ℤ) - (P.pos j s).val|) =
        ((n : ℤ)*(n+1)-2)/3 ∨
      (∑ s, |((P.pos i s).val : ℤ) - (P.pos j s).val|) =
        ((n : ℤ)*(n+1)-2)/3 + 2) :=
  (layoutOf latin).equality hn

example {L : Fin n → Fin n → Fin n} (latin : IsLatin L) (r s : Fin n) :
    L r ((layoutOf latin).pos r s) = s :=
  (Equiv.ofBijective (L r) (latin.1 r)).apply_symm_apply s

example (h : n % 3 = 1) (h' : n ≤ 85) :
    ∃ (L : Fin n → Fin n → Fin n) (lat : IsLatin L),
      (layoutOf lat).imbalance = 4*(n : ℚ)*(n-1)/9 :=
  through85 n h h'

example : Attains 1 := order1
example : Attains 85 := order85

-- The first is not a permutation. The second is a permutation but misses the window.
example : Cyclic.test 4 (unpack 0x03020000) = false := by decide +kernel
example : Cyclic.test 7 (unpack 0x06050403020100) = false := by decide +kernel

#print axioms Layout.row_total
#print axioms Layout.slack_identity
#print axioms Layout.lower
#print axioms Layout.equality
#print axioms Layout.long_degree
#print axioms Cyclic.sound
#print axioms order82
#print axioms through85
#print axioms order85
#print axioms order97
#print axioms Layout.extreme_switches
#print axioms Layout.imbalance_switches

#print axioms Fold.distance
#print axioms Fold.compression
#print axioms Fold.reduced_two
#print axioms Fold.reduced_minus
#print axioms Fold.no_williams

#print axioms Frame.cuts
#print axioms Frame.coercive
#print axioms Frame.frame_bound
#print axioms Frame.two_symbols
#print axioms Frame.sign_energy
#print axioms Frame.aligned_energy
#print axioms Frame.tight
#print axioms Frame.crossing
#print axioms Frame.distinct_halves
#print axioms Frame.unique_opposites
#print axioms Balance.Partition.selection
#print axioms Balance.Partition.identity
#print axioms Balance.Partition.bound

example {m : ℕ} {L : Fin n → Fin n → Fin n} (latin : IsLatin L)
    (f : Fin n → Fin m) (h : ∀ a, m * #{i | f i = a} = n) :
    |(n:ℤ)^2*(n+1)*m*(m-1) - 6*Balance.Partition.energy (layoutOf latin) f| ≤
      (m:ℤ)^2 * (layoutOf latin).triple :=
  Balance.Partition.bound (layoutOf latin) f h

example {m : ℕ} (hm : n = 2*m) (hn : n % 3 = 1) (h4 : n > 4)
    {L : Fin n → Fin n → Fin n} (latin : IsLatin L)
    (opt : (layoutOf latin).imbalance = 4*(n : ℚ)*(n-1)/9) :
    Function.Injective (Frame.mark (layoutOf latin) m) :=
  Frame.distinct_halves (layoutOf latin) hn ((layoutOf latin).equality hn |>.mp opt) hm h4

example (pr : (n+1).Prime) (hn : n % 6 = 4) :
    ∃ (L : Fin n → Fin n → Fin n) (h : IsLatin L),
      (layoutOf h).imbalance ≤ (n:ℚ)^2 * (3+4*((Nat.log 2 n:ℚ)+1)^2) := by
  obtain ⟨L,h,_,bound⟩ := Prime.prime_bound pr (by omega)
  exact ⟨L,h,bound⟩

#print axioms Restrict.energy_eq
#print axioms Restrict.bracket
#print axioms Restrict.aligned
#print axioms Growth.comparison
#print axioms Growth.obstruction88
#print axioms Growth.large88
#print axioms Growth.splice_cost
#print axioms Growth.splice88
#print axioms Growth.transport
#print axioms Growth.cost_transport

example {L : Fin 87 → Fin 87 → Fin 87} {K : Fin 88 → Fin 88 → Fin 88}
    (h : IsLatin L) (k : IsLatin K)
    (a : Fin 86 ↪ Fin 87) (b : Fin 86 ↪ Fin 88) (c : Fin 87 ↪ Fin 88)
    (z : Fin 88) (u : Equiv.Perm (Fin 87)) (w : Fin 88)
    (move : Growth.Splice (layoutOf h) (layoutOf k) a b c z u)
    (hw : ∀ s, c s ≠ w) (hs : StrictMono fun i => (layoutOf k).pos (b i) w)
    (ha : (layoutOf h).triple = 0) :
    41144 ≤ (layoutOf k).triple :=
  Growth.splice88 a b c z u w move hw hs ha

#print axioms Adjacent.share
#print axioms Adjacent.price
#print axioms Adjacent.dual
#print axioms Adjacent.all_checks
#print axioms Adjacent.tested_bound
#print axioms Adjacent.one_place

example {L : Fin 88 → Fin 88 → Fin 88} (latin : IsLatin L)
    {b : ℕ} (hb : b < 89) (h : Adjacent.WithinOne (layoutOf latin) b) :
    4*(88 : ℚ)*87/9 + 228 ≤ (layoutOf latin).imbalance :=
  Adjacent.one_place hb h

#print axioms Fold.mixed_margin
#print axioms Mixed.weighted
#print axioms Mixed.different_shifts

example {L : Fin n → Fin n → Fin n} (latin : IsLatin L)
    (hn : n % 6 = 4) (Q : Fin n → Fin n → ℤ) {u v : Equiv.Perm (Fin n)}
    (h : Mixed.Model Q u v) :
    9 * (layoutOf latin).imbalance - 4*(n : ℚ)*(n-1) +
        20 * ((∑ i, ∑ s, |(((layoutOf latin).pos i s).val : ℤ) - Q i s| : ℤ) : ℚ) ≥
      2*(n : ℚ)*(n-28)/3 :=
  Mixed.different_shifts (layoutOf latin) hn Q h

#print axioms Fold.ranks_spec
#print axioms Interval.discrepancy
#print axioms Interval.potential_total
#print axioms Prime.ordinary
#print axioms Prime.exceptional
#print axioms Prime.not_optimal
#print axioms Prime.finite_bound
#print axioms Prime.prime_bound

#print axioms Mixed.classification
#print axioms Cover.exclusion
#print axioms Cover.masks_ok
#print axioms Cover.from_family
#print axioms Cover.sound
#print axioms Mixed.family_bounds
#print axioms Mixed.no23
#print axioms Mixed.no29
#print axioms Mixed.is_model
example (hp : (n+1).Prime) (hm : n % 6 = 4) :
    (∃ (L : Fin n → Fin n → Fin n) (latin : IsLatin L),
      Mixed.Fits hp (layoutOf latin) ∧ (layoutOf latin).imbalance = 4*(n:ℚ)*(n-1)/9)
      ↔ n = 4 ∨ n = 10 :=
  Mixed.classification hp hm
