import Direct.FirstPins
import Direct.FirstRules

/-! The finite first-match bound controls simultaneous leakage over an arbitrary competing family. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

namespace Product

variable {n d k r : ℕ} {I : Type} {p α β : ℚ}

def density (A : Point n) (F : Point n → Prop) :=
  chance (1/2) univ (fun T => F (A ∪ T))

theorem density_pos (A : Point n) (F : Point n → Prop) : 0 ≤ density A F :=
  chance_pos (by norm_num) (by norm_num) _ _

/-- Counting under the uniform law. -/
theorem uniform (E : Point n → Prop) :
    chance (1/2) univ E = (1/2 : ℚ)^n * (univ.filter E).card := by
  unfold chance avg
  rw [powerset_univ]
  have same (T : Point n) : wt (1/2) univ T = (1/2 : ℚ)^n := by
    have le : T.card ≤ n := by simpa using card_le_univ T
    rw [wt,card_univ,Fintype.card_fin,show (1:ℚ)-1/2 = 1/2 by norm_num,
       ← pow_add,Nat.add_sub_of_le le]
  simp only [same,←mul_sum]
  congr 1
  simp only [bit, ← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem sub_iff (A B T : Point n) : B \ A ⊆ T ↔ B ⊆ A ∪ T := by
  constructor
  · intro h i hi
    by_cases ha : i ∈ A
    · exact mem_union_left _ ha
    exact mem_union_right _ (h (mem_sdiff.mpr ⟨hi,ha⟩))
  · intro h i hi
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (h hb)).resolve_left ha

/-- Charge a single competitor on A to its original leakage on B.
The common pin values are encoded by measuring agreement with the anchor. -/
theorem charge (A B : Point n) (F : Point n → Prop) :
    (1/2 : ℚ)^A.card * chance (1/2) univ
      (fun T => B \ A ⊆ T ∧ F (A ∪ T)) ≤
      (1/2 : ℚ)^B.card * density B F := by
  simp only [sub_iff]
  unfold density
  have e := force (1/2) (subset_univ A) (fun T => B ⊆ T ∧ F T)
  exact e.ge.trans ((chance_mono (by norm_num) (by norm_num) _
    (fun _ h => h.2)).trans (force (1/2) (subset_univ B) F).le)

theorem two_events (lo : 0 ≤ p) (hi : p ≤ 1) (S : Point n)
    {F G H : Point n → Prop} (sub : ∀ T, F T → G T ∨ H T) :
    chance p S F ≤ chance p S G + chance p S H := by
  unfold chance
  rw [← add]
  apply mono lo hi
  intro T
  apply le_trans (bitmono (sub T))
  by_cases g : G T <;> by_cases h : H T <;> norm_num [bit,g,h]

/-- The signal retains positive mass on the decreasing event after
charging the approximating sub-DNF. The factor λ may vary with the
size of the pin. -/
theorem residual (A : Point n) (F : Point n → Prop) (signal : α ≤ density A F)
    (Y : Finset I) (B : I → Point n) (w : ∀ y ∈ Y, (B y).card ≤ d)
    (err : 0 ≤ β)
    (leak : ∀ y ∈ Y, (1/2 : ℚ)^(B y).card * density (B y) F ≤
      (1/2 : ℚ)^A.card * β)
    (budget : Rules.Budget n d k r) :
    α - (1/2 : ℚ)^n*r - k*β ≤
      density A (fun U => ∀ y ∈ Y, ¬ B y ⊆ U) := by
  let C := fun y => B y \ A
  have short : ∀ y ∈ Y, (C y).card ≤ d := fun y hy =>
    (card_le_card sdiff_subset).trans (w y hy)
  obtain ⟨W,sub,num,small⟩ := Rules.compress Y C short budget
  let R := fun T => Rules.missed Y W C T
  let D := fun T => ∀ y ∈ Y, ¬ B y ⊆ A ∪ T
  let G := fun y T => C y ⊆ T ∧ F (A ∪ T)
  let U := fun T => ∃ y ∈ W, G y T
  have g : chance (1/2) univ U ≤ (k : ℚ)*β := by
    apply le_trans (union_bound (by norm_num) (by norm_num) univ W G)
    calc
      _ ≤ ∑ _ ∈ W, β := by
        refine sum_le_sum (fun y hy => ?_)
        exact le_of_mul_le_mul_left ((charge A (B y) F).trans (leak y (sub hy))) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr num) err
  have rem : chance (1/2) univ R ≤ (1/2 : ℚ)^n * r := by
    rw [uniform]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) (by positivity)
  have a : density A F ≤ chance (1/2) univ D +
      chance (1/2) univ (fun T => R T ∨ U T) := by
    apply two_events (by norm_num) (by norm_num)
    intro T hit
    by_cases safe : D T
    · exact Or.inl safe
    apply Or.inr
    by_cases some : ∃ y ∈ W, C y ⊆ T
    · obtain ⟨y,hy,incl⟩ := some
      exact Or.inr ⟨y,hy,incl,hit⟩
    apply Or.inl
    refine ⟨?_,some⟩
    by_contra! no
    exact safe (fun y hy h => no y hy ((sub_iff _ _ _).mpr h))
  have b : chance (1/2) univ (fun T => R T ∨ U T) ≤
      chance (1/2) univ R + chance (1/2) univ U :=
    two_events (by norm_num) (by norm_num) _ (fun _ h => h)
  change _ ≤ chance (1/2) univ D
  linarith only [a,b,signal,g,rem]

end Product

end Direct.First
