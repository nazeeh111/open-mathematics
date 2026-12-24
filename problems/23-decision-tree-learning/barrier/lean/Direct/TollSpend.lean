import Direct.TollHit

/-! Exact integer updates for price decrements and direct mistakes. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {q : Fb I} {k : ℕ}
    {a : I → ℕ} {i : I}

def weight (a : I → ℕ) (N : Finset I) : ℕ := 2^(∑ j ∈ N, a j)
def total (q : Fb I) (Y : Finset I) (a : I → ℕ) : ℕ :=
  ∑ N ∈ pools q Y, weight a N

def debit (a : I → ℕ) (i : I) := fun j => if j = i then a j - 1 else a j

omit [Fintype I] in
theorem credit_halves (p : 0 < a i) (N : Finset I) :
    2 * weight (debit a i) N + (if i ∈ N then weight a N else 0) = 2 * weight a N := by
  have agree : ∀ T : Finset I, i ∉ T → (∑ j ∈ T, debit a i j) = ∑ j ∈ T, a j := by
    intro T h
    apply sum_congr rfl
    intro j hj
    have ne : j ≠ i := by rintro rfl; exact h hj
    simp [debit,ne]
  unfold weight
  by_cases inside : i ∈ N
  · have d : (∑ j ∈ N, a j) = (∑ j ∈ N, debit a i j)+1 := by
      rw [← add_sum_erase N _ inside,← add_sum_erase N (debit a i) inside,
        agree _ (by simp)]
      simp [debit]
      omega
    rw [if_pos inside,d,pow_succ]
    omega
  rw [if_neg inside,agree _ inside,Nat.add_zero]

theorem debit_total (q : Fb I) (Y : Finset I) (p : 0 < a i) :
    2 * total q Y (debit a i) + vote (pools q Y) (weight a) i = 2 * total q Y a := by
  unfold total vote
  rw [mul_sum,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun N _ => credit_halves p N

theorem pools_insert (q : Fb I) (Y : Finset I) (i : I) :
    pools q (insert i Y) = (pools q Y).filter (fun N => i ∉ N) := by
  ext N
  simp only [pools,mem_filter]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨a,fun j jn jy => b _ jn (mem_insert_of_mem jy)⟩,fun v => b _ v (mem_insert_self ..)⟩
  rintro ⟨⟨c,e⟩,n⟩
  refine ⟨c,?_⟩
  intro j hj h
  rcases mem_insert.mp h with rfl|hy
  · exact n hj
  exact e j hj hy

theorem wrong_total (q : Fb I) (a : I → ℕ) (Y : Finset I) (i : I) :
    total q (insert i Y) a + vote (pools q Y) (weight a) i = total q Y a := by
  unfold total vote
  rw [pools_insert,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun N _ => ?_
  by_cases h : i ∈ N <;> simp [h]

end Direct.Toll
