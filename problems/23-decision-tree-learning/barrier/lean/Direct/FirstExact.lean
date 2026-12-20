import Direct.FirstScan

/-! Attainment of every cap by the scanner, and finite comparison for any signed list. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

variable {U : Type} [Fintype U] {n d m : ℕ} {x : U → Point n}

def names (o : Order x d) := univ.image o.rule

@[simp] theorem mem_names (o : Order x d) (i : ℕ) :
    i ∈ names o ↔ 0 < (region o i).card := by
  simp [names,card_pos,Finset.Nonempty]

theorem capped_layers (o : Order x d) (J : Finset ℕ) (m : ℕ) :
    capped o J m =
      ∑ a ∈ range m, (J.filter (fun i => a < (region o i).card)).card := by
  have e (k : ℕ) : min k m = ∑ a ∈ range m, if a < k then 1 else 0 := by
    have eq : (range m).filter (fun a => a < k) = range (min k m) := by
      ext a
      simp [lt_min_iff,and_comm]
    rw [←sum_filter,eq,sum_const,card_range]
    simp
  rw [capped]
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [←sum_filter,sum_const]
  simp

/-- Every cap is attained by the same list. -/
theorem exact_cap (d : ℕ) (bound : m ≤ 2^n) :
    capped (Scan.list n d) (names (Scan.list n d)) m = limit n d m := by
  apply le_antisymm (cap Function.injective_id _ _ bound)
  rw [limit,capped_layers]
  refine sum_le_sum ?_
  intro a ha
  have small := lt_of_lt_of_le (mem_range.mp ha) bound
  rw [← slot_count]
  apply card_le_card_of_injOn (Scan.place d)
  · intro S hs
    have more := (Scan.realized small hs).2
    exact mem_filter.mpr ⟨(mem_names _ _).mpr (Nat.zero_lt_of_lt more), more⟩
  · intro S hs T ht
    exact Scan.place_inj ((Scan.in_terms _).mpr (Scan.realized small hs).1)
      ((Scan.in_terms _).mpr (Scan.realized small ht).1)

/-- Comparison in the capped-sum form of majorization. -/
theorem least (o : Order (id : Point n → Point n) d) (m : ℕ) (bound : m ≤ 2^n) :
    capped o (names o) m ≤ capped (Scan.list n d) (names (Scan.list n d)) m := by
  rw [exact_cap d bound]
  exact cap Function.injective_id o _ bound

end Direct.First
