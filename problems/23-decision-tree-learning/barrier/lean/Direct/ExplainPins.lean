import Direct.ExplainFill

/-! The conditional expectation argument giving a short pin. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Short

variable {I E : Type} [Fintype I] [DecidableEq I]

/-- Number of avoiding sequences, summed over the remaining terms.
Use the positive literal sets for A. Empty positions (including mask
bits) may be drawn but the pin uses only positions in the union. -/
def avoidCount (A : E → Finset I) (V : Finset E) (k : ℕ) :=
  ∑ e ∈ V, (Fintype.card I - (A e).card)^k

theorem avoid_succ (A : E → Finset I) (V : Finset E) (k : ℕ) :
    (∑ i, avoidCount A (V.filter fun e => i ∉ A e) k) =
      avoidCount A V (k+1) := by
  simp only [avoidCount,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have eq : (univ.filter fun i => i ∉ A e) = univ \ A e := by ext; simp
  have num := card_sdiff_add_card_eq_card (subset_univ (A e))
  rw [card_univ] at num
  have le := card_le_univ (A e)
  have h : (univ \ A e).card = Fintype.card I - (A e).card := by omega
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,Nat.cast_id,h,pow_succ,mul_comm]

theorem pin (A : E → Finset I) (V : Finset E) (k : ℕ)
    (rare : avoidCount A V k < Fintype.card I ^ k) :
    ∃ S : Finset I, S.card ≤ k ∧ (∀ i ∈ S, ∃ e ∈ V, i ∈ A e) ∧
      ∀ e ∈ V, ∃ i ∈ S, i ∈ A e := by
  induction k generalizing V with
  | zero =>
    have eq : V = ∅ := by
      have h : V.card < 1 := by
        simpa only [avoidCount,pow_zero,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using rare
      exact card_eq_zero.mp (by omega)
    exact ⟨∅,by simp [eq]⟩
  | succ k ih =>
    have good : ∃ i, avoidCount A (V.filter fun e => i ∉ A e) k < Fintype.card I ^ k := by
      refine Classical.byContradiction fun none => ?_
      have h (i) : Fintype.card I ^ k ≤ avoidCount A (V.filter fun e => i ∉ A e) k :=
        le_of_not_gt fun e => none ⟨i,e⟩
      apply not_le_of_gt rare
      rw [← avoid_succ,pow_succ,mul_comm]
      simpa using sum_le_sum (fun i (_ : i ∈ univ) => h i)
    obtain ⟨i,hi⟩ := good
    obtain ⟨S,small,used,hit⟩ := ih _ hi
    have incurred (j) (hj : j ∈ S) : ∃ e ∈ V, j ∈ A e := by
      obtain ⟨e,he,v⟩ := used j hj
      exact ⟨e,(mem_filter.mp he).1,v⟩
    have carry (e) (he : e ∈ V) (miss : i ∉ A e) : ∃ j ∈ S, j ∈ A e :=
      hit e (mem_filter.mpr ⟨he,miss⟩)
    by_cases has : ∃ e ∈ V, i ∈ A e
    · refine ⟨insert i S,(card_insert_le _ _).trans (by omega),?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | h
        · exact has
        exact incurred _ h
      intro e he
      by_cases here : i ∈ A e
      · exact ⟨i,mem_insert_self _ _,here⟩
      obtain ⟨j,hj,ok⟩ := carry e he here
      exact ⟨j,mem_insert_of_mem hj,ok⟩
    exact ⟨S,by omega,incurred,fun e he => carry _ he (fun e' => has ⟨e,he,e'⟩)⟩

end Short

end Direct.Explain
