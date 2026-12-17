import Direct.PrimeChoice
import Direct.PrimeMass

/-! The two extra charges. Each depends on prescribed interior
pins and on whether the exterior alone forces a chosen coefficient. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

set_option maxHeartbeats 1400000
variable {I : Type} [DecidableEq I] {f : Fn I} {B U T P : Finset I}
    {i j : I} {x y o : Input I}

def forces (B : Finset I) (P : Finset I) (x : Input I) (g : Fn I) (v : Bool) :=
  ∀ y, Agrees (P \ B) y x → g y = v

theorem can_pass {g : Fn I} (h : ¬forces B P x g false) :
    ∃ y, Agrees (P \ B) y x ∧ g y = true := by
  unfold forces at h
  push_neg at h
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,a,by simpa using b⟩

theorem add_group (mono : Mono f P x) (proper : U.card < B.card)
    (inside : T ⊆ B) (matchB : ∀ i ∈ P, i ∈ B → i ∈ T ∨ (i ∈ U ∧ o i = x i))
    (changed : ∀ i ∈ T, x i ≠ o i)
    (openC : ¬forces B P x (coeff f B o U) false) :
    ∃ V ⊆ T, V.Nonempty ∧ (B ⊆ U ∪ V ∨ occurs f B o (U ∪ V)) := by
  obtain ⟨y,agree,live⟩ := can_pass openC
  by_cases dis : Disjoint U T
  · by_cases big : B ⊆ U ∪ T
    · refine ⟨T,Subset.refl _,?_,Or.inl big⟩
      by_contra empty
      rw [not_nonempty_iff_eq_empty.mp empty,union_empty] at big
      exact (not_le.mpr proper) (card_le_card big)
    obtain ⟨V,le,ne,hit⟩ := force_group mono inside dis matchB changed
      (sdiff_nonempty.mpr big) agree live
    exact ⟨V,le,ne,Or.inr ⟨y,hit⟩⟩
  obtain ⟨i,hu,ht⟩ := not_disjoint_iff.mp dis
  have eq : U ∪ {i} = U := union_eq_left.mpr (singleton_subset_iff.mpr hu)
  refine ⟨{i},singleton_subset_iff.mpr ht,singleton_nonempty _,Or.inr ?_⟩
  rw [eq]
  exact ⟨y,live⟩

namespace Prices

variable (b : Prices f B o) (P : Finset I) (x : Input I)

def extra (i : I) (sign : Bool) :=
  forces B P x (coeff f B o (b.miss i)) sign

def literal (i : I) : ℝ :=
  if i ∈ P then
    if x i = o i then
      (1-b.w i) + (if rank f B o i = B.card ∨ b.extra P x i false then b.w i else 0)
    else
      b.w i + (if rank f B o i = 1 ∧ b.extra P x i true then b.w i else 0)
  else 0

def adds (i j : I) :=
  i ∈ P ∧ x i = o i ∧ j ∈ P ∧ x j ≠ o j ∧
    (loss f B o i j = B.card ∨ forces B P x (second f B o i j) false)

def supplement (i j : I) : ℝ :=
  if b.w j < b.w i ∧ rank f B o j ≤ rank f B o i+1 ∧
      adds (f := f) (B := B) (o := o) P x i j then b.w i - b.w j else 0

def payment : ℝ := (∑ i ∈ B, b.literal P x i) + ∑ i ∈ B, ∑ j ∈ B, b.supplement P x i j

theorem literal_pos (i : I) : 0 ≤ b.literal P x i := by
  have lo := b.pos i
  have hi := b.half i
  unfold literal
  split_ifs <;> linarith

theorem supplement_pos (i j : I) : 0 ≤ b.supplement P x i j := by
  unfold supplement
  split
  · rename_i h
    exact sub_nonneg.mpr h.1.le
  exact le_rfl

theorem one_zeros {i : I} (hi : i ∈ P) (zero : x i = o i) :
    1-b.w i ≤ b.literal P x i := by
  have lo := b.pos i
  rw [literal,if_pos hi,if_pos zero]
  split <;> linarith

theorem active {i : I} (hi : i ∈ P) (one : x i ≠ o i) :
    b.w i ≤ b.literal P x i := by
  have lo := b.pos i
  rw [literal,if_pos hi,if_neg one]
  split <;> linarith

theorem portion_le {T : Finset I} (sub : T ⊆ B) :
    (∑ j ∈ T, b.literal P x j) ≤ b.payment P x := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := b.literal P x) sub
    (fun i _ _ => b.literal_pos P x i))
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    b.supplement_pos P x i j)

theorem literal_le (hi : i ∈ B) : b.literal P x i ≤ b.payment P x := by
  simpa using b.portion_le P x (singleton_subset_iff.mpr hi)

theorem add_one (hi : i ∈ B) (sub : T ⊆ B) (out : i ∉ T) :
    b.literal P x i + ∑ j ∈ T, b.literal P x j ≤ b.payment P x := by
  have t := b.portion_le P x (insert_subset hi sub)
  rwa [sum_insert out] at t

theorem two_bits (hi : i ∈ B) (hj : j ∈ B) (neq : i ≠ j) :
    b.literal P x i + b.literal P x j + b.supplement P x i j ≤ b.payment P x := by
  have e := sum_le_sum_of_subset_of_nonneg (f := b.literal P x)
    (insert_subset hi (singleton_subset_iff.mpr hj)) (fun i _ _ => b.literal_pos P x i)
  rw [sum_insert (show i ∉ ({j} : Finset I) by simpa using neq),sum_singleton] at e
  exact add_le_add e
    ((single_le_sum (f := b.supplement P x i) (fun j _ => b.supplement_pos P x i j) hj).trans
      (single_le_sum (f := fun i => ∑ j ∈ B, b.supplement P x i j)
        (fun i _ => sum_nonneg fun j _ => b.supplement_pos P x i j) hi))

theorem active_sum {v : ℕ} (sub : T ⊆ P) (act : ∀ i ∈ T, x i ≠ o i)
    (cap : ∀ i ∈ T, rank f B o i ≤ v) :
    (T.card:ℝ)*Price.p v ≤ ∑ i ∈ T, b.literal P x i := by
  have pay : ∀ i ∈ T, Price.p v ≤ b.literal P x i :=
    fun i hi => (Price.falling (cap i hi)).trans
      ((b.fair.lower i).trans (b.active P x (sub hi) (act i hi)))
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum pay

end Prices
end Direct.Primes
