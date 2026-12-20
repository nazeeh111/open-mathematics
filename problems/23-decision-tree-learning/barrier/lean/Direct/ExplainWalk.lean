import Direct.ExplainEpoch

/-! Failure bound for extracting a maximal monomial over any field. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Walk

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K]
  {p : Finset I → Finset J → K} {S : Finset I} {d : ℕ}

/-- The answer is correct if the polynomial has a nonzero raw
coefficient at S and none strictly above it. -/
def answer (p : Finset I → Finset J → K) (S : Finset I) :=
  (∃ Z, raw p S Z ≠ 0) ∧ (∀ U, S ⊂ U → ∀ Z, raw p U Z = 0)

/-- Failure probability, with the indicator evaluated only at the end.
One epoch starts with 4·2^d units of comparison weight. -/
def failure (a : Depth I) (p : Finset I → Finset J → K) (d : ℕ) :
    ℕ → Finset I → ℚ
  | 0 => fun S => ind (¬answer p S)
  | l+1 => epoch a p d (failure a p d l) (quota d) (quota d)

variable [DecidableEq J]

theorem amplified (a : Depth I) (ok : live p S) (low : totalBelow (d+1) p)
    (l : ℕ) : 2^l * failure a p d l S ≤ remain p S := by
  induction l generalizing S with
  | zero =>
    rw [failure,pow_zero,one_mul,remain]
    change ind (¬answer p S) ≤ (left p S : ℚ)
    by_cases e : answer p S
    · rw [ind,if_neg (not_not.mpr e)]
      positivity
    rw [ind,if_pos e]
    exact_mod_cast (show 1 ≤ left p S from
      Nat.one_le_iff_ne_zero.mpr (fun z => e (done ok z)))
  | succ l ih =>
    rw [failure,pow_succ,mul_comm ((2:ℚ)^l) 2]
    exact halves a ok low (fun _ h => ih h)

/-- The expectation uses fresh uniform inputs exactly where the
algorithm draws new ones and reuses each retained mask. -/
theorem walk_bound (a : Depth I) (low : totalBelow (d+1) p)
    (ne : ∃ X Z, p X Z ≠ 0) (l : ℕ) :
    2^l * failure a p d l ∅ ≤ Fintype.card I := by
  obtain ⟨X,Z,nz⟩ := ne
  obtain ⟨A,top⟩ := choose_monomial (fun U => p U Z) ⟨X,nz⟩
  have ok : live p ∅ := ⟨A,empty_subset _,Z,top.1⟩
  exact (amplified a ok low l).trans (by
    unfold remain
    exact_mod_cast left_initial p ∅)

end Walk

end Direct.Explain
