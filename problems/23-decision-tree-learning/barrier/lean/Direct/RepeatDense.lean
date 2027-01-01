import Direct.RepeatDenseCube
import Direct.RepeatPivot
import Mathlib.Algebra.Order.Field.Rat

/-!
# One small set of names for a dense subfamily

With density at most 2^(3D) and face probabilities at least 2^(-a),
use the ceiling of D/a independent draws. Large intersection mass forces
a small union of supports. Counting these tuples bounds the family by
2^(2D) times one local count. The set of names is an existence witness.
No search for it is required.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Dense

/-- Write the ceiling of D/a as k+1. Since k+a ≤ D, the union bound
over the k+1 possible draws fits inside the exponent 2D. -/
theorem draw_budget {a D : ℕ} (ha : 1 ≤ a) (hD : a ≤ D) :
    let t := (D-1)/a + 1
    3*D + a*t ≤ 5*D ∧ 3*D + a*t < t * (4*a+1) ∧ t * 2^(a*t+1) ≤ 2^(2*D) := by
  let k := (D-1)/a
  have floor : k*a ≤ D-1 := Nat.div_mul_le_self _ _
  have ceil : D-1 < (k+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have slack : k+a ≤ D := by
    by_cases hz : k = 0
    · omega
    have decomp : k*a = (k-1)*a+a := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
    have low := Nat.mul_le_mul_left (k-1) ha
    rw [Nat.mul_one] at low
    omega
  have prod : a*(k+1) = k*a+a := by ring
  change 3*D + a*(k+1) ≤ 5*D ∧ 3*D + a*(k+1) < (k+1)*(4*a+1) ∧
    (k+1) * 2^(a*(k+1)+1) ≤ 2^(2*D)
  refine ⟨by omega, ?_, ?_⟩
  · rw [show (k+1)*(4*a+1) = 4*((k+1)*a)+(k+1) by ring, Nat.mul_comm a (k+1)]
    refine lt_of_le_of_lt ?_ (Nat.lt_add_of_pos_right (Nat.succ_pos k))
    omega
  calc
    _ ≤ 2^k * 2^(a*(k+1)+1) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2^(k + (a*(k+1)+1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

variable {I A K : Type} [DecidableEq I] [Fintype I]

/-- A single set B of at most 5D names covers all but 4a positions in
at least a 2^(-2D) fraction of the family. No width hypothesis is needed. -/
theorem dense_family [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : Input I → K) (S : Finset A) (supp : A → Finset I) (value : A → Input I)
    {a D : ℕ} (ha : 1 ≤ a) (hD : a ≤ D) (nonempty : S.Nonempty)
    (hw : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1)
    (density : ∀ x, w x * (Fintype.card (Input I) : K) ≤ 2 ^ (3*D))
    (popular : ∀ f ∈ S, 1 ≤ mass w (fun x => Agrees (supp f) x (value f)) * 2 ^ a) :
    ∃ B : Finset I, B.card ≤ 5*D ∧
      S.card ≤ 2^(2*D) * (S.filter fun f => (supp f \ B).card ≤ 4*a).card := by
  obtain ⟨budget, growth, factor⟩ := draw_budget ha hD
  obtain ⟨B, hb, count⟩ := dense_faces w S supp value nonempty hw norm density popular
    budget growth
  exact ⟨B, hb, count.trans (Nat.mul_le_mul_right _ factor)⟩

/-- The same conclusion with the common budgets 6D, 6a and 2^(4D). -/
theorem dense_family_six [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : Input I → K) (S : Finset A) (supp : A → Finset I) (value : A → Input I)
    {a D : ℕ} (ha : 1 ≤ a) (hD : a ≤ D) (nonempty : S.Nonempty)
    (hw : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1)
    (density : ∀ x, w x * (Fintype.card (Input I) : K) ≤ 2 ^ (3*D))
    (popular : ∀ f ∈ S, 1 ≤ mass w (fun x => Agrees (supp f) x (value f)) * 2 ^ a) :
    ∃ B : Finset I, B.card ≤ 6*D ∧
      S.card ≤ 2^(4*D) * (S.filter fun f => (supp f \ B).card ≤ 6*a).card := by
  obtain ⟨B, hb, count⟩ := dense_family w S supp value ha hD nonempty hw norm density popular
  refine ⟨B, by omega, count.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (card_le_card ?_))⟩
  intro f hf
  obtain ⟨mem, outside⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem, by omega⟩

/-- Point weights for the uniform distribution conditioned on E. -/
def conditionalWeight {X : Type} (E : Finset X) (x : X) : ℚ :=
  if x ∈ E then 1 / (E.card : ℚ) else 0

theorem conditional_mass {X : Type} [Fintype X] (E : Finset X) (p : X → Prop) :
    mass (conditionalWeight E) p = ((E.filter p).card : ℚ) / E.card := by
  have eq : (univ.filter p).filter (fun x => x ∈ E) = E.filter p := by
    ext x
    simp [and_comm]
  unfold mass conditionalWeight
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one_div]

/-- Cardinality form for a uniform law conditioned on an event E. -/
theorem event_family (E : Finset (Input I)) (S : Finset A)
    (supp : A → Finset I) (value : A → Input I)
    {a D : ℕ} (ha : 1 ≤ a) (hD : a ≤ D) (nonempty : S.Nonempty)
    (density : Fintype.card (Input I) ≤ E.card * 2^(3*D))
    (popular : ∀ f ∈ S, E.card ≤ (Pivot.face (supp f) (value f) ∩ E).card * 2^a) :
    ∃ B : Finset I, B.card ≤ 5*D ∧
      S.card ≤ 2^(2*D) * (S.filter fun f => (supp f \ B).card ≤ 4*a).card := by
  have pos : (0 : ℚ) < E.card := by
    apply Nat.cast_pos.mpr
    exact Nat.pos_of_ne_zero fun hz => by
      have h := Fintype.card_pos.trans_le density
      simp [hz] at h
  refine dense_family (conditionalWeight E) S supp value ha hD nonempty ?_ ?_ ?_ ?_
  · intro x
    unfold conditionalWeight
    split
    · exact div_nonneg zero_le_one pos.le
    exact le_rfl
  · have eq := conditional_mass E (fun _ => True)
    simpa [mass, div_self pos.ne'] using eq
  · intro x
    unfold conditionalWeight
    split
    · rw [one_div, inv_mul_eq_div, div_le_iff₀ pos, mul_comm]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℚ)).mpr density
    rw [zero_mul]
    exact pow_nonneg (by norm_num) _
  intro f hf
  have eq : E.filter (fun x => Agrees (supp f) x (value f)) =
      Pivot.face (supp f) (value f) ∩ E := by
    ext x
    simp [Pivot.face, and_comm]
  rw [conditional_mass, eq, div_mul_eq_mul_div, le_div_iff₀ pos, one_mul]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_le (α := ℚ)).mpr (popular f hf)

/-- Apply the count to the prefixes admitting one fixed test i. The raw
split bound supplies the density of the entire pivotal event. When the
outside allowance already covers all positions, popularity is unused. -/
theorem pivotal_family (f : Input I → Bool) (i : I) (S : Finset A)
    (supp : A → Finset I) (value : A → Input I) {m D : ℕ}
    (width : ∀ u ∈ S, (supp u).card ≤ D)
    (split : ∀ u ∈ S, Fintype.card (Input I) ≤
      (Pivot.face (supp u) (value u) ∩ Pivot.pivots f i).card * 2^(3*D))
    (popular : m+2 ≤ D → ∀ u ∈ S, (Pivot.pivots f i).card ≤
      (Pivot.face (supp u) (value u) ∩ Pivot.pivots f i).card * 2^(m+2)) :
    ∃ B : Finset I, B.card ≤ 5*D ∧ S.card ≤ 2^(2*D) *
      (S.filter fun u => (supp u \ B).card ≤ min D (4*(m+2))).card := by
  rcases S.eq_empty_or_nonempty with empty | nonempty
  · exact ⟨∅, by simp [empty]⟩
  by_cases full : D ≤ 4*(m+2)
  · refine ⟨∅, by simp, ?_⟩
    rw [min_eq_left full]
    have eq : (S.filter fun u => (supp u \ ∅).card ≤ D) = S := by
      exact filter_true_of_mem fun u hu => (card_le_card sdiff_subset).trans (width u hu)
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have hd : m+2 ≤ D := by omega
  rw [min_eq_right (by omega : 4*(m+2) ≤ D)]
  obtain ⟨u, hu⟩ := nonempty
  have density : Fintype.card (Input I) ≤ (Pivot.pivots f i).card * 2^(3*D) :=
    (split u hu).trans (Nat.mul_le_mul_right _ (card_le_card inter_subset_right))
  exact event_family (Pivot.pivots f i) S supp value (by omega) hd ⟨u, hu⟩ density (popular hd)

end Direct.Repetition.Dense
