import Direct.ExplainPairs

/-! Localizing short coordinate sets by two incidence averages. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Plane

variable {I G L : Type} [DecidableEq I] [Fintype G] [Nonempty G]

/-- If each bit lies in at most a sets, some set has at most the
average load. Used once for the disjoint groups and once for lines. -/
theorem light (W : G → Finset I) (S : Finset I) {a : ℕ}
    (degree : ∀ i ∈ S, (univ.filter fun g => i ∈ W g).card ≤ a) :
    ∃ g, Fintype.card G * (S ∩ W g).card ≤ S.card * a := by
  obtain ⟨g,_,m⟩ := exists_min_image univ (fun g => (S ∩ W g).card) univ_nonempty
  refine ⟨g,?_⟩
  have eq : (∑ j, (S ∩ W j).card) = ∑ i ∈ S, (univ.filter fun j => i ∈ W j).card := by
    simp_rw [← Short.mass]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have e (j) : Short.occ W j i = if i ∈ W j then 1 else 0 := by
      by_cases h : i ∈ W j <;> simp [Short.occ,h]
    simp [e,← sum_filter]
  apply le_trans _ (show (∑ j, (S ∩ W j).card) ≤ S.card*a by
    rw [eq]
    simpa using sum_le_card_nsmul S _ _ degree)
  simpa using sum_le_sum m

variable [Fintype L] [Nonempty L]

/-- Local budgets for the two sets of coordinates that are
enumerated in the deterministic construction. -/
theorem locate (W : G → Finset I) (A : G → L → Finset I)
    {s u v q : ℕ}
    (groups : ∀ i, (univ.filter fun g => i ∈ W g).card ≤ 1)
    (lines : ∀ g i, (univ.filter fun l => i ∈ A g l).card ≤ q)
    (inside : ∀ g l, A g l ⊆ W g)
    (sizeG : s ≤ Fintype.card G * u) (sizeL : u*q ≤ Fintype.card L * v)
    (S : Finset I) (short : S.card ≤ s) :
    ∃ g l, (S ∩ W g).card ≤ u ∧ (S ∩ A g l).card ≤ v := by
  obtain ⟨g,hg⟩ := light W S (fun i _ => groups i)
  rw [mul_one] at hg
  have good := Nat.le_of_mul_le_mul_left (hg.trans (short.trans sizeG)) Fintype.card_pos
  obtain ⟨l,hl⟩ := light (A g) (S ∩ W g) (fun i _ => lines g i)
  rw [inter_assoc,inter_eq_right.mpr (inside g l)] at hl
  exact ⟨g,l,good,Nat.le_of_mul_le_mul_left
    (hl.trans ((Nat.mul_le_mul_right _ good).trans sizeL)) Fintype.card_pos⟩

end Plane

end Direct.Explain
