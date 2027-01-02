import Direct.SectionPriceMask
import Mathlib.Algebra.BigOperators.Field

/-!
# Exact mean switch activity under masks

Pair each mask with an independent input. Outside the mandatory overwrite
set, exchange its value bit with the input bit whenever the flag is on.
This involution preserves all requirements. It turns the masked section
into the original section with only the mandatory overwrite applied.
-/

open Finset UniformBarrier Direct.Section.Splice Direct.Repetition.Prune
namespace Direct.Section.Price

variable {I : Type} [DecidableEq I] {A B : Finset I}

def swap (A : Finset I) (p : Input (I ⊕ I) × Input I) : Input (I ⊕ I) × Input I :=
  (Sum.elim (fun i => p.1 (.inl i))
      (fun i => if i ∉ A ∧ p.1 (.inl i) = true then p.2 i else p.1 (.inr i)),
    fun i => if i ∉ A ∧ p.1 (.inl i) = true then p.1 (.inr i) else p.2 i)

theorem swap_swap (A : Finset I) (p : Input (I ⊕ I) × Input I) : swap A (swap A p) = p := by
  apply Prod.ext
  · funext j
    cases j with
    | inl i => rfl
    | inr i =>
      by_cases h : i ∉ A ∧ p.1 (.inl i) = true <;> simp [swap, h]
  · funext i
    by_cases h : i ∉ A ∧ p.1 (.inl i) = true <;> simp [swap, h]

def swapEquiv (A : Finset I) : (Input (I ⊕ I) × Input I) ≃ (Input (I ⊕ I) × Input I) :=
  ⟨swap A, swap A, swap_swap A, swap_swap A⟩

variable [Fintype I] {w : Input I} {z : Input (I ⊕ I)}

theorem swap_required (x : Input I) :
    (swap A (z, x)).1 ∈ required A B w ↔ z ∈ required A B w := by
  have eq (j) (hj : j ∈ coordinates A B) : (swap A (z, x)).1 j = z j := by
    rcases mem_union.mp hj with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      rfl
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      simp [swap, hi]
  rw [mem_required, mem_required]
  exact ⟨fun h i hi => (eq i hi).symm.trans (h i hi),
    fun h i hi => (eq i hi).trans (h i hi)⟩

theorem swap_input (disj : Disjoint A B) (req : z ∈ required A B w) (x u : Input I) :
    applyMask (swap A (z, x)).1 (splice B u (swap A (z, x)).2) =
      splice A w (splice B u x) := by
  funext i
  by_cases ha : i ∈ A
  · obtain ⟨flag, value⟩ := forced_bits req ha
    simp [applyMask, swap, splice, flag, value, ha]
  by_cases hb : i ∈ B
  · simp [applyMask, swap, splice, free_bits disj req hb, ha, hb]
  cases hz : z (.inl i) <;> simp [applyMask, swap, splice, hz, ha, hb]

def mark (A B : Finset I) (w : Input I) (z : Input (I ⊕ I)) : ℚ :=
  if z ∈ required A B w then 1 else 0

def activeBit (f : Event I) (B : Finset I) (x : Input I) : ℚ :=
  if Active f B x then 1 else 0

theorem activity_avg (f : Event I) (B : Finset I) :
    activity f B = avg (activeBit f B) := by
  simp only [activity, contexts, avg, activeBit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem activity_nonneg (f : Event I) (B : Finset I) : 0 ≤ activity f B :=
  div_nonneg (Nat.cast_nonneg _) (volume_pos I).le

theorem activity_le_one (f : Event I) (B : Finset I) : activity f B ≤ 1 := by
  rw [activity, div_le_iff₀ (volume_pos I), one_mul]
  exact Nat.cast_le.mpr (card_le_univ _)

/-- The exact cost of the required mask bits. -/
theorem mark_avg (A B : Finset I) (w : Input I) :
    avg (mark A B w) = 1 / 2 ^ (coordinates A B).card := by
  have eq : (univ.filter fun z => z ∈ required A B w) = required A B w := by ext; simp
  simp only [mark, avg, ← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one]
  rw [div_eq_div_iff (volume_pos _).ne' (by positivity), one_mul]
  exact_mod_cast required_card A B w

/-- Weight every masked activity by the indicator of the required mask bits. -/
def score (f : Event I) (A B : Finset I) (w : Input I) (z : Input (I ⊕ I)) : ℚ :=
  mark A B w z * activity (masked f z) B

theorem swap_active (f : Event I) (disj : Disjoint A B) (w x : Input I)
    (z : Input (I ⊕ I)) :
    mark A B w (swap A (z, x)).1 *
      activeBit (masked f (swap A (z, x)).1) B (swap A (z, x)).2 =
    mark A B w z * activeBit (fun y => f (splice A w y)) B x := by
  by_cases req : z ∈ required A B w
  · simp only [mark, swap_required, if_pos req, activeBit, Active, masked, swap_input disj req]
  · simp only [mark, swap_required, if_neg req, zero_mul]

theorem score_avg (f : Event I) (disj : Disjoint A B) (w : Input I) :
    avg (score f A B w) = avg (mark A B w) * activity (fun y => f (splice A w y)) B := by
  let F (p : Input (I ⊕ I) × Input I) :=
    mark A B w p.1 * activeBit (masked f p.1) B p.2
  have total :
      (∑ z, mark A B w z * ∑ x, activeBit (masked f z) B x) =
      (∑ z, mark A B w z) * ∑ x, activeBit (fun y => f (splice A w y)) B x := by
    calc
      _ = ∑ p, F p := by rw [Fintype.sum_prod_type]; simp only [F, mul_sum]
      _ = ∑ p, F (swapEquiv A p) := (Equiv.sum_comp (swapEquiv A) F).symm
      _ = _ := by
        rw [Fintype.sum_prod_type, sum_mul]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x _ => swap_active f disj w x z
  simp only [score, activity_avg, avg, ← mul_div_assoc, ← sum_div]
  rw [total]
  ring

end Direct.Section.Price
