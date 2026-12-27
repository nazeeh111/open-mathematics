import Transpose
import Mathlib.Data.Matrix.Mul

/-!
# From the squarefree coefficient to the original affine equations

Every chosen copy may be switched on or off, independently of the
other copies. A fixed translation then excludes zero at all positions.
-/

noncomputable section
namespace AJT.WangYang
open MvPolynomial Finset

variable {I J K : Type} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

private def leading (P Q : MvPolynomial J K) (d : ℕ) : Prop :=
  P.totalDegree ≤ d ∧ Q.totalDegree ≤ d ∧
  ∀ a, Finsupp.degree a = d → coeff a P = coeff a Q

omit [Fintype J] [DecidableEq J] in
private lemma leading.mul {P Q R S : MvPolynomial J K} {d n : ℕ}
    (h : leading P Q d) (g : leading R S n) :
    leading (P*R) (Q*S) (d+n) := by
  classical
  refine ⟨(totalDegree_mul ..).trans (Nat.add_le_add h.1 g.1),
    (totalDegree_mul ..).trans (Nat.add_le_add h.2.1 g.2.1), ?_⟩
  intro a ha
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨b,c⟩ bc
  simp only [mem_antidiagonal] at bc
  rw [← bc, Finsupp.degree_add] at ha
  change coeff b P * coeff c R = coeff b Q * coeff c S
  by_cases hb : d < b.degree
  · rw [coeff_eq_zero_of_totalDegree_lt (h.1.trans_lt hb),
      coeff_eq_zero_of_totalDegree_lt (h.2.1.trans_lt hb), zero_mul, zero_mul]
  by_cases hc : n < c.degree
  · rw [coeff_eq_zero_of_totalDegree_lt (g.1.trans_lt hc),
      coeff_eq_zero_of_totalDegree_lt (g.2.1.trans_lt hc), mul_zero, mul_zero]
  rw [h.2.2 b (by omega), g.2.2 c (by omega)]

omit [Fintype J] [DecidableEq J] in
private lemma leading.one : leading (1 : MvPolynomial J K) 1 0 :=
  ⟨le_of_eq totalDegree_one, le_of_eq totalDegree_one, fun _ _ => rfl⟩

omit [DecidableEq J] in
private lemma row_leading (v : J → K) (c : K) :
    leading (lin v ^ 4) ((lin v - C c)^4 - 1) 4 := by
  have l : (lin v).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  have shift : leading (lin v) (lin v - C c) 1 := by
    refine ⟨l, (totalDegree_sub ..).trans (max_le l (by simp)), ?_⟩
    intro a ha
    have lt : (C c : MvPolynomial J K).totalDegree < a.degree := by
      rw [ha, totalDegree_C]; decide
    rw [coeff_sub, coeff_eq_zero_of_totalDegree_lt lt, sub_zero]
  have all : ∀ n : ℕ, leading (lin v ^ n) ((lin v - C c)^n) n := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using (leading.one (J := J) (K := K))
    | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul shift
  have h := all 4
  refine ⟨h.1, (totalDegree_sub ..).trans (max_le h.2.1 (by simp)), ?_⟩
  intro a ha
  have lt : (1 : MvPolynomial J K).totalDegree < a.degree := by
    rw [ha, totalDegree_one]; decide
  rw [coeff_sub, coeff_eq_zero_of_totalDegree_lt lt, sub_zero, h.2.2 a ha]

omit [DecidableEq J] [Fintype I] [DecidableEq I] in
private lemma all_leading (B : I → J → K) (c : I → K) (t : Finset I) :
    leading (∏ i ∈ t, lin (B i) ^ 4)
      (∏ i ∈ t, ((lin (B i) - C (c i)) ^ 4 - 1)) (t.card*4) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [prod_empty, card_empty, zero_mul]; exact leading.one
  | @insert i t hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_not_mem hi,
        add_mul, one_mul, add_comm]
    exact (row_leading _ _).mul ih

omit [Fintype J] [DecidableEq J] in
lemma bits_degree (s : Finset J) : (bits s).degree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bits]
  | @insert i t hi ih =>
    rw [bits_insert hi, Finsupp.degree_add, ih, card_insert_of_not_mem hi, add_comm]
    simp

abbrev F := ZMod 5

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The exponent four at every coordinate of a finite type. -/
def fours (I : Type) [Fintype I] : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 4)

omit [DecidableEq I] in
@[simp] lemma fours_apply (i : I) : fours I i = 4 := rfl

/-- Any set of 4n copies with the specified top coefficient
has subset sums covering the entire ambient space. -/
theorem binary (B : I → J → F) (s : Finset J)
    (len : s.card = Fintype.card I * 4)
    (nz : coeff (fours I) (∏ j ∈ s, lin (fun i => B i j)) ≠ 0)
    (c : I → F) :
    ∃ z : J → F, (∀ j, z j = 0 ∨ z j = 1) ∧ (∀ j ∉ s, z j = 0) ∧
      ∀ i, ∑ j, B i j * z j = c i := by
  have h := all_leading B c univ
  let P := ∏ i, ((lin (B i) - C (c i)) ^ 4 - 1)
  have deg : (bits s).degree = (univ : Finset I).card * 4 :=
    (bits_degree s).trans len
  have hP : coeff (bits s) P ≠ 0 := by
    unfold P
    rw [← h.2.2 (bits s) deg]
    change coeff (bits s) (rows B (fours I)) ≠ 0
    rw [transpose]
    apply mul_ne_zero _ nz
    apply prod_ne_zero_iff.mpr
    intro i _
    rw [fours_apply]
    decide
  have exactDeg : P.totalDegree = (bits s).degree := by
    apply le_antisymm (deg.symm ▸ h.2.1)
    exact le_of_not_gt fun lt => hP (coeff_eq_zero_of_totalDegree_lt lt)
  let grid : J → Finset F := fun j => if j ∈ s then {0,1} else {0}
  have size : ∀ j, bits s j < (grid j).card := by
    intro j
    by_cases hj : j ∈ s <;> simp [grid, bits_at, hj]
  obtain ⟨z,hz,good⟩ := combinatorial_nullstellensatz_exists_eval_nonzero P
    (bits s) hP exactDeg grid size
  refine ⟨z, ?_, ?_, ?_⟩
  · intro j
    specialize hz j
    by_cases hj : j ∈ s
    · simpa [grid, hj] using hz
    · exact Or.inl (by simpa [grid, hj] using hz)
  · intro j hj
    simpa [grid, hj] using hz j
  intro i
  unfold P at good
  rw [map_prod] at good
  have r := prod_ne_zero_iff.mp good i (mem_univ i)
  simp only [lin, map_sub, map_pow, map_one, map_sum, map_mul, eval_C, eval_X] at r
  have test : ∀ a : ZMod 5, a^4 - 1 ≠ 0 → a = 0 := by decide
  exact sub_eq_zero.mp (test _ r)

#print axioms binary
end AJT.WangYang
end
