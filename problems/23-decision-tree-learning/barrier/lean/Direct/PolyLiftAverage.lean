import Direct.PolyLiftDegree
import Mathlib.Algebra.Order.Ring.Abs

/-! Independent random flips of the bits at a fixed vertex. Each flip probability
may itself depend on many selectors. A term of the original polynomial only
uses the probabilities of the bits in its own support. -/

open Finset Direct.PolyFlip
namespace Direct.PolySign

variable {I J : Type} [DecidableEq I] {d m : ℕ}

/-- Average over the set of bits that flip, allowing flips only inside `R`. -/
private noncomputable def average (R : Finset I) (w : I → ℝ) (f : Finset I → ℝ) : ℝ :=
  ∑ Z ∈ R.powerset, (∏ i ∈ R, if i ∈ Z then w i else 1 - w i) * f Z

private theorem average_insert {R : Finset I} {i : I} (hi : i ∉ R)
    (w : I → ℝ) (f : Finset I → ℝ) :
    average (insert i R) w f =
      (1 - w i) * average R w f + w i * average R w (fun Z => f (insert i Z)) := by
  unfold average
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro Z hZ
    have out : i ∉ Z := fun h => hi (mem_powerset.mp hZ h)
    rw [prod_insert hi, if_neg out, mul_assoc]
  · apply sum_congr rfl
    intro Z _
    have same : (∏ k ∈ R, if k ∈ insert i Z then w k else 1 - w k) =
        ∏ k ∈ R, if k ∈ Z then w k else 1 - w k := by
      apply prod_congr rfl
      intro k hk
      have ne : k ≠ i := fun e => hi (e ▸ hk)
      simp [ne]
    rw [prod_insert hi, if_pos (mem_insert_self _ _), same, mul_assoc]

/-- Summing over a bit outside the support simply removes it. -/
private theorem average_restrict {S R : Finset I} (sub : S ⊆ R)
    (w : I → ℝ) (f : Finset I → ℝ)
    (dep : ∀ i, i ∉ S → ∀ Z, f (insert i Z) = f Z) :
    average R w f = average S w f := by
  induction R using Finset.strongInductionOn
  rename_i R ih
  by_cases eq : R = S
  · rw [eq]
  have ss : S ⊂ R := ⟨sub, fun h => eq (Subset.antisymm h sub)⟩
  obtain ⟨i, hi, sub'⟩ := ssubset_iff_exists_subset_erase.mp ss
  have free : (fun Z => f (insert i Z)) = f := funext (dep i (subset_erase.mp sub').2)
  calc
    _ = average (insert i (R.erase i)) w f := by rw [insert_erase hi]
    _ = average (R.erase i) w f := by
      rw [average_insert (not_mem_erase _ _), free, ← add_mul, sub_add_cancel, one_mul]
    _ = _ := ih _ (erase_ssubset hi) sub'

private theorem average_bound (R : Finset I) (w : I → ℝ) (f : Finset I → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) {A : ℝ} (hb : ∀ Z, |f Z| ≤ A) :
    |average R w f| ≤ A := by
  induction R using Finset.induction_on generalizing f with
  | empty => simpa [average] using hb ∅
  | @insert i R hi ih =>
    have pos := (hw i).1
    have neg := sub_nonneg.mpr (hw i).2
    rw [average_insert hi]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg neg, abs_of_nonneg pos]
    calc
      _ ≤ (1 - w i) * A + w i * A :=
        add_le_add (mul_le_mul_of_nonneg_left (ih f hb) neg)
          (mul_le_mul_of_nonneg_left (ih _ fun Z => hb (insert i Z)) pos)
      _ = A := by rw [← add_mul, sub_add_cancel, one_mul]

private theorem average_deterministic [Fintype I] (w : I → ℝ) (f : Finset I → ℝ)
    (T : Finset I) (hw : ∀ i, w i = if i ∈ T then 1 else 0) :
    average univ w f = f T := by
  unfold average
  rw [sum_eq_single_of_mem T (mem_powerset.mpr (subset_univ _))]
  · have one : (∏ i, if i ∈ T then w i else 1 - w i) = 1 := by
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ T <;> simp [hw, hi]
    rw [one, one_mul]
  · intro Z _ hne
    have miss : ¬∀ i, i ∈ Z ↔ i ∈ T := fun h => hne (Finset.ext h)
    obtain ⟨i, hi⟩ := not_forall.mp miss
    rw [prod_eq_zero (mem_univ i), zero_mul]
    by_cases hz : i ∈ Z
    · have ht : i ∉ T := fun ht => hi (iff_of_true hz ht)
      simp [hw, hz, ht]
    · have ht : i ∈ T := by
        by_contra out
        exact hi (iff_of_false hz out)
      simp [hw, hz, ht]

private theorem degree_average (S : Finset I) (f : Finset I → ℝ)
    (w : I → (J → Bool) → ℝ) (hw : ∀ i, DegreeLE m (w i)) :
    DegreeLE (S.card * m) (fun z => average S (fun i => w i z) f) := by
  unfold average
  refine degree_sum S.powerset
    (fun Z z => (∏ i ∈ S, if i ∈ Z then w i z else 1 - w i z) * f Z) ?_
  intro Z _
  refine degree_mul (d := S.card * m) (e := 0) ?_ (degree_const (f Z))
  refine degree_prod S (fun i z => if i ∈ Z then w i z else 1 - w i z) ?_
  intro i _
  by_cases hi : i ∈ Z
  · simp only [if_pos hi]
    exact hw i
  · simp only [if_neg hi]
    exact degree_sub (degree_const 1) (hw i)

/-- Flip the original bits independently with probabilities of degree at most
`m`. At a zero-one vector of probabilities the average is an ordinary value. -/
theorem average_lift [Fintype I] {p : (I → Bool) → ℝ} (hp : DegreeLE d p)
    (x : I → Bool) {A : ℝ} (hb : ∀ y, |p y| ≤ A) (w : I → (J → Bool) → ℝ)
    (hw : ∀ i, DegreeLE m (w i)) (hr : ∀ i z, 0 ≤ w i z ∧ w i z ≤ 1) :
    ∃ h : (J → Bool) → ℝ, DegreeLE (m * d) h ∧ (∀ z, |h z| ≤ A) ∧
      ∀ z (T : Finset I), (∀ i, w i z = if i ∈ T then 1 else 0) →
        h z = p (fun i => if i ∈ T then !(x i) else x i) := by
  let y (Z : Finset I) (i : I) := if i ∈ Z then !(x i) else x i
  let h (z : J → Bool) := average univ (fun i => w i z) (fun Z => p (y Z))
  refine ⟨h, ?_, fun z => average_bound univ _ _ (fun i => hr i z) (fun Z => hb (y Z)),
    fun z T ht => average_deterministic _ _ T ht⟩
  obtain ⟨U, s, f, eq, supports⟩ := hp
  let g (u : U) (Z : Finset I) := f u (y Z)
  have repr : h = fun z => ∑ u ∈ s, average univ (fun i => w i z) (g u) := by
    funext z
    simp only [h, average, eq, g, mul_sum]
    rw [sum_comm]
  rw [repr]
  refine degree_sum s (fun u z => average univ (fun i => w i z) (g u)) ?_
  intro u hu
  obtain ⟨S, small, depends⟩ := supports u hu
  have dep : ∀ i, i ∉ S → ∀ Z, g u (insert i Z) = g u Z := by
    intro i hi Z
    apply depends
    intro k hk
    have ne : k ≠ i := fun e => hi (e ▸ hk)
    simp [y, ne]
  simp only [average_restrict (subset_univ S) _ (g u) dep]
  exact degree_mono (degree_average S (g u) w hw)
    ((Nat.mul_comm S.card m).le.trans (Nat.mul_le_mul_left m small))

end Direct.PolySign
