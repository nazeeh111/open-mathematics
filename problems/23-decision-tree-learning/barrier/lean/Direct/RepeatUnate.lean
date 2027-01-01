import Direct.RepeatDense
import Direct.RepeatFilterUniform

/-!
# Estimating pivotal mass from a single label per example

A fixed mask makes a unate target increasing. On a face where i is free,
pair each word with its flip at i. Every changing pair contributes with
one sign, determined by the i-th mask bit. Thus the absolute value of
the signed mean equals the fraction of the whole cube that is both on
the face and pivotal. Neither the mask nor a second label is used in
the sample statistic.
-/

open Finset UniformBarrier Direct.Repetition.Pivot
open scoped Classical
noncomputable section
namespace Direct.Repetition.Unate

variable {I J : Type} {f : Input I → Bool}

/-- Complement the coordinates indicated by the mask. -/
def complement (mask x : Input I) : Input I := fun j =>
  if mask j then !(x j) else x j

theorem complement_twice (mask x : Input I) : complement mask (complement mask x) = x := by
  funext j
  cases h : mask j <;> simp [complement, h]

def IsUnate (f : Input I → Bool) : Prop :=
  ∃ mask : Input I, Monotone (fun x => f (complement mask x))

theorem increasing (up : Monotone f) : IsUnate f :=
  ⟨fun _ => false, up⟩

/-- The first argument is the observed bit and the second is the label.
The value is twice the label, with sign given by the bit. -/
def signed (bit label : Bool) : ℚ :=
  if label then (if bit then 2 else -2) else 0

theorem signed_bound (bit label : Bool) : |signed bit label| ≤ 2 := by
  cases bit <;> cases label <;> norm_num [signed]

variable [DecidableEq I]

/-- The preferred direction may vary with i, but is independent of x. -/
theorem IsUnate.direction (u : IsUnate f) (i : I) :
    ∃ d : Bool, ∀ x, f (endpoint i d x) ≤ f (endpoint i (!d) x) := by
  obtain ⟨mask, up⟩ := u
  refine ⟨mask i, fun x => ?_⟩
  have ordered : complement mask (endpoint i (mask i) x) ≤
      complement mask (endpoint i (!(mask i)) x) := by
    intro j
    by_cases hj : j = i
    · subst j
      cases h : mask i <;> simp [complement, endpoint, h]
    simp [complement, endpoint, hj]
  simpa only [complement_twice] using up ordered

private theorem signed_endpoints (lo hi d : Bool)
    (h : (if d then hi else lo) ≤ (if d then lo else hi)) :
    signed false lo + signed true hi = if lo ≠ hi then 2 * (if d then -1 else 1) else 0 := by
  have bad : ¬ true ≤ false := by decide
  cases d <;> cases lo <;> cases hi <;> norm_num [signed, bad] at h ⊢

variable [Fintype I] {S : Finset I} {a : Input I} {i : I} {d : Bool}

theorem flip_mem (free : i ∉ S) (x : Input I) :
    x ∈ face S a ↔ Filter.flip i x ∈ face S a := by
  have same (j : I) (hj : j ∈ S) : Filter.flip i x j = x j := by
    have ne : j ≠ i := fun e => free (e ▸ hj)
    simp [Filter.flip, ne]
  simp only [face, mem_filter, mem_univ, true_and]
  exact ⟨fun h j hj => (same j hj).trans (h j hj),
    fun h j hj => (same j hj).symm.trans (h j hj)⟩

theorem signed_pair (dir : ∀ x, f (endpoint i d x) ≤ f (endpoint i (!d) x)) (x : Input I) :
    signed (x i) (f x) + signed (Filter.flip i x i) (f (Filter.flip i x)) =
      if x ∈ pivots f i then 2 * (if d then -1 else 1) else 0 := by
  have now : endpoint i (x i) x = x := by
    funext j
    by_cases h : j = i <;> simp [endpoint, h]
  have other : endpoint i (!(x i)) x = Filter.flip i x := by
    funext j
    by_cases h : j = i <;> simp [endpoint, Filter.flip, h]
  have pair : signed (x i) (f x) + signed (Filter.flip i x i) (f (Filter.flip i x)) =
      signed false (f (endpoint i false x)) + signed true (f (endpoint i true x)) := by
    rw [show Filter.flip i x i = !(x i) by simp [Filter.flip]]
    cases bit : x i <;> simp [bit] at now other <;> simp [now, other, add_comm]
  rw [pair]
  simp only [pivots, mem_filter, mem_univ, true_and]
  apply signed_endpoints
  cases d <;> exact dir x

/-- The orientation sign factors out of the entire sum. -/
theorem signed_sum (dir : ∀ x, f (endpoint i d x) ≤ f (endpoint i (!d) x))
    (free : i ∉ S) (a : Input I) :
    (∑ x ∈ face S a, signed (x i) (f x)) =
      (if d then -1 else 1) * ((face S a ∩ pivots f i).card : ℚ) := by
  have paired := sum_congr (s₁ := face S a) rfl fun x _ => signed_pair dir x
  have same : (∑ x ∈ face S a, signed (Filter.flip i x i) (f (Filter.flip i x))) =
      ∑ x ∈ face S a, signed (x i) (f x) :=
    sum_equiv (Filter.flip i) (flip_mem free) (fun _ _ => rfl)
  have eq : (face S a).filter (fun x => x ∈ pivots f i) = face S a ∩ pivots f i := by
    ext x
    simp
  rw [sum_add_distrib, same, ← sum_filter, eq, sum_const, nsmul_eq_mul] at paired
  linarith only [paired]

def probability (E : Finset (Input I)) : ℚ :=
  (E.card : ℚ) / Fintype.card (Input I)

/-- Joint probability, before conditioning on the face. -/
def mass (f : Input I → Bool) (S : Finset I) (a : Input I) (i : I) : ℚ :=
  probability (face S a ∩ pivots f i)

theorem mass_empty (f : Input I → Bool) (a : Input I) (i : I) :
    mass f ∅ a i = probability (pivots f i) := by
  simp [mass, face, Agrees]

variable [Fintype J]

/-- An indexed sample allows equal words to occur several times.
Off-face words contribute zero and stay in the denominator. -/
def signedMoment (Q : J → Input I) (label : J → Bool) (S : Finset I) (a : Input I) (i : I) : ℚ :=
  (∑ j, if Agrees S (Q j) a then signed (Q j i) (label j) else 0) / Fintype.card J

/-- On the uniform cube the absolute signed moment is exactly p(i,F). -/
theorem signed_identity (u : IsUnate f) (free : i ∉ S) (a : Input I) :
    |signedMoment id f S a i| = mass f S a i := by
  obtain ⟨d, dir⟩ := u.direction i
  have sign : |(if d then -1 else 1 : ℚ)| = 1 := by
    cases d <;> simp
  unfold signedMoment
  rw [← sum_filter]
  change |(∑ x ∈ face S a, signed (x i) (f x)) / (Fintype.card (Input I) : ℚ)| = _
  rw [signed_sum dir free, abs_div, abs_mul, sign, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  rfl

def empirical (Q : J → Input I) (label : J → Bool) (S : Finset I) (a : Input I) (i : I) : ℚ :=
  |signedMoment Q label S a i|

/-- This is an accuracy event for the signed sample means themselves. -/
def GoodMoments (f : Input I → Bool) (Q : J → Input I) (label : J → Bool) (D : ℕ) (η : ℚ) : Prop :=
  ∀ S : Finset I, S.card ≤ D → ∀ a i, i ∉ S →
    |signedMoment Q label S a i - signedMoment id f S a i| ≤ η

/-- Different ways to obtain the estimates can use the same split tests. -/
def Accurate (f : Input I → Bool) (est : Finset I → Input I → I → ℚ) (D : ℕ) (η : ℚ) : Prop :=
  ∀ S : Finset I, S.card ≤ D → ∀ a i, i ∉ S → |est S a i - mass f S a i| ≤ η

theorem GoodMoments.accurate {Q : J → Input I} {label : J → Bool} {D : ℕ} {η : ℚ}
    (good : GoodMoments f Q label D η) (u : IsUnate f) : Accurate f (empirical Q label) D η := by
  intro S width a i free
  rw [empirical, ← signed_identity u free a]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (good S width a i free)

end Direct.Repetition.Unate
