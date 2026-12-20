import Direct.PeakSchedule
import Direct.PeakRecords
import Mathlib.Order.Interval.Finset.Nat

/-! Packing disjoint preceding intervals and counting simultaneous matches for adaptive forecasts. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

namespace Windows
variable {H i j t : ℕ}

def Gap (H : ℕ) (A : Finset ℕ) :=
  ∀ i ∈ A, ∀ j ∈ A, i < j → i+H ≤ j

/-- Keep at least one end point per H spoiled end points. The preceding
windows are disjoint, including the case in which the gap equals H. -/
theorem pack (A : Finset ℕ) (pos : 0 < H) :
    ∃ T ⊆ A, Gap H T ∧ A.card ≤ H*T.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain e|ne := A.eq_empty_or_nonempty
    · subst A
      exact ⟨∅,Subset.rfl,by simp [Gap],by simp⟩
    let a := A.min' ne
    have m : a ∈ A := min'_mem _ ne
    let U := A.filter (fun i => a+H ≤ i)
    have d : a ∉ U := by simp [U,Nat.ne_of_gt pos]
    have smaller : U ⊂ A :=
      ⟨filter_subset _ _,fun v => d (v m)⟩
    obtain ⟨T,sub,gap,num⟩ := ih U smaller
    have inc : A ⊆ Ico a (a+H) ∪ U := by
      intro x hx
      rcases lt_or_ge x (a+H) with p|p
      · exact mem_union_left _ (mem_Ico.mpr ⟨min'_le _ _ hx,p⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hx,p⟩)
    refine ⟨insert a T,insert_subset m (sub.trans smaller.1),?_,?_⟩
    · intro x v y z l
      rcases mem_insert.mp v with rfl|v <;> rcases mem_insert.mp z with rfl|z
      · omega
      · exact (mem_filter.mp (sub z)).2
      · have := (mem_filter.mp (sub v)).2
        omega
      exact gap x v y z l
    have e := (card_le_card inc).trans (card_union_le _ _)
    rw [Nat.card_Ico] at e
    rw [card_insert_of_not_mem (fun v => d (sub v)),Nat.mul_succ]
    omega

theorem exclusive {T : Finset ℕ} (sep : Gap H T) (a : i ∈ T) (b : j ∈ T)
    (u : t < i ∧ i ≤ t+H) (v : t < j ∧ j ≤ t+H) : i = j := by
  rcases lt_trichotomy i j with l|e|l
  · have := sep i a j b l
    omega
  · exact e
  have := sep j b i a l
  omega

/-- The total number of bets in the selected preceding windows. -/
theorem volume {T : Finset ℕ} (sep : Gap H T) (A : Finset ℕ)
    (q : ℕ) (dense : ∀ j ∈ T, q ≤ (A.filter fun i => i < j ∧ j ≤ i+H).card) :
    T.card*q ≤ (T.biUnion fun j => A.filter fun i => i < j ∧ j ≤ i+H).card := by
  have dis : (T : Set ℕ).PairwiseDisjoint
      (fun j => A.filter fun i => i < j ∧ j ≤ i+H) := by
    intro i a j b ne
    exact disjoint_left.mpr fun _ s t =>
      ne (exclusive sep a b (mem_filter.mp s).2 (mem_filter.mp t).2)
  rw [card_biUnion dis]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum dense

/-- Union over descriptions fixed before revealing any bets. A description
may fail to make enough forecasts on some inputs. -/
theorem any_hit {Ω J : Type} (C : Finset Ω) (A : Finset J) (F E : J → Ω → ℕ)
    (fair : ∀ j ∈ A, Forecast.Process Ω C (F j) (E j)) (L : ℕ) :
    2^L * (C.filter fun x => ∃ j ∈ A, L ≤ F j x ∧ E j x = 0).card ≤ A.card*C.card := by
  let V (j : J) := C.filter fun x => L ≤ F j x ∧ E j x = 0
  have sub : (C.filter fun x => ∃ j ∈ A, L ≤ F j x ∧ E j x = 0) ⊆ A.biUnion V := by
    intro x hx
    obtain ⟨m,j,u,y⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨j,u,mem_filter.mpr ⟨m,y⟩⟩
  have h := sum_le_sum (s := A) (fun j u => Forecast.hit (fair j u) L)
  rw [← mul_sum,sum_const,nsmul_eq_mul] at h
  exact (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans h

end Windows

end Direct.Peak
