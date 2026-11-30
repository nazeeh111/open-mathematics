import Mathlib.Data.Nat.GCD.Basic

namespace PalletLoading

/-- Words represent the same phase invariant if one can insert or delete blocks
of a single phase of length equal to the period. -/
inductive PhaseEquivalent {α : Type} (period : ℕ) : List α → List α → Prop
  | refl (word) : PhaseEquivalent period word word
  | symm : PhaseEquivalent period u v → PhaseEquivalent period v u
  | trans : PhaseEquivalent period u v → PhaseEquivalent period v w →
      PhaseEquivalent period u w
  | erase (pre post : List α) (phase : α) :
      PhaseEquivalent period (pre ++ List.replicate period phase ++ post) (pre ++ post)

namespace PhaseEquivalent

private theorem shrink {α : Type} (period count : ℕ) (pre post : List α) (phase : α) :
    PhaseEquivalent period
      (pre ++ List.replicate (count + period) phase ++ post)
      (pre ++ List.replicate count phase ++ post) := by
  simpa only [List.replicate_append_replicate, List.append_assoc] using
    (PhaseEquivalent.erase (period := period) (pre ++ List.replicate count phase) post phase)

/-- Deleting a whole number of blocks preserves a homogeneous subword's remainder. -/
theorem removeMultiples {α : Type} (period remainder blocks : ℕ)
    (pre post : List α) (phase : α) :
    PhaseEquivalent period
      (pre ++ List.replicate (remainder + period * blocks) phase ++ post)
      (pre ++ List.replicate remainder phase ++ post) := by
  induction blocks with
  | zero =>
    simpa only [Nat.mul_zero, Nat.add_zero] using
      (PhaseEquivalent.refl (period := period) (pre ++ List.replicate remainder phase ++ post))
  | succ count ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (shrink period _ pre post phase).trans ih

theorem remainderCongruence {α : Type} (period i j : ℕ) (hi : i % period = j % period)
    (pre post : List α) (phase : α) :
    PhaseEquivalent period
      (pre ++ List.replicate i phase ++ post) (pre ++ List.replicate j phase ++ post) := by
  have left := removeMultiples period (i % period) (i / period) pre post phase
  have right := removeMultiples period (j % period) (j / period) pre post phase
  rw [Nat.mod_add_div] at left right
  rw [hi] at left
  exact left.trans right.symm

end PhaseEquivalent

private theorem countsCongruentOfLe {a b i j u v : ℕ} (coprime : b.Coprime a)
    (ordered : i ≤ j) (sameHeight : a * i + b * u = a * j + b * v) :
    i % b = j % b := by
  have diff : a * (j - i) = b * u - b * v := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have divides : b ∣ j - i := by
    apply coprime.dvd_of_dvd_mul_left
    rw [diff]
    exact Nat.dvd_sub (dvd_mul_right b u) (dvd_mul_right b v)
  have writeCount : j = i + (j - i) := by omega
  have modZero := Nat.mod_eq_zero_of_dvd divides
  calc
    i % b = (i + (j - i)) % b := by
      conv_lhs => rw [← Nat.mod_mod i b, ← Nat.add_zero (i % b), ← modZero]
      exact (Nat.add_mod i (j - i) b).symm
    _ = j % b := by rw [← writeCount]

/-- Equal total heights force the counts of the first type to agree modulo the
height of the second type. -/
theorem countsCongruentOfSameHeight {a b i j u v : ℕ} (coprime : b.Coprime a)
    (sameHeight : a * i + b * u = a * j + b * v) :
    i % b = j % b := by
  rcases Nat.le_total i j with ordered | ordered
  · exact countsCongruentOfLe coprime ordered sameHeight
  · exact (countsCongruentOfLe coprime ordered sameHeight.symm).symm

/-- At a cut between two full columns, a gap between persisting tiles is
retiled at equal height. Every ending or starting tile of a given type in
this gap has the cut's phase. Both projected words preserve their invariant
when this gap is replaced, with arbitrary unchanged prefixes and suffixes. -/
theorem phaseWordsOfEqualHeightGap {a b i j u v : ℕ} (coprime : a.Coprime b)
    (sameHeight : a * i + b * u = a * j + b * v)
    (leftA rightA leftB rightB : List ℕ) (phaseA phaseB : ℕ) :
    PhaseEquivalent b
      (leftA ++ List.replicate i phaseA ++ rightA)
      (leftA ++ List.replicate j phaseA ++ rightA) ∧
    PhaseEquivalent a
      (leftB ++ List.replicate u phaseB ++ rightB)
      (leftB ++ List.replicate v phaseB ++ rightB) := by
  refine ⟨PhaseEquivalent.remainderCongruence b i j
    (countsCongruentOfSameHeight coprime.symm sameHeight) leftA rightA phaseA, ?_⟩
  apply PhaseEquivalent.remainderCongruence
  apply countsCongruentOfSameHeight coprime
  simpa only [Nat.add_comm] using sameHeight

end PalletLoading

#print axioms PalletLoading.phaseWordsOfEqualHeightGap
