import SupportBound

/-! At a fixed total count n the test k*c+(n-k)*d+e ≤ T cuts out
an integer interval of possible orientation counts. Here e is the loss
forced by a common modulus. An empty interval is encoded by (n+1,0). -/

namespace PalletLoading.Support

/-- Endpoints are inclusive, and the lower endpoint may exceed the upper. -/
def interval (n c d e T : ℕ) : ℕ × ℕ :=
  if T<n*min c d+e then (n+1,0)
  else if d<c then (0,min n ((T-(n*d+e))/(c-d)))
  else if c<d then (n-((T-(n*c+e))/(d-c)),n)
  else (0,n)

variable {n c d e T k : ℕ}

private theorem price (hk : k≤n) (h : d≤c) :
    k*c+(n-k)*d+e = k*(c-d)+(n*d+e) := by
  calc
    _ = k*((c-d)+d)+(n-k)*d+e := by rw [Nat.sub_add_cancel h]
    _ = k*(c-d)+((k+(n-k))*d+e) := by ring
    _ = _ := by rw [Nat.add_sub_of_le hk]

theorem interval_iff :
    (interval n c d e T).1 ≤ k ∧ k ≤ (interval n c d e T).2 ↔
      k ≤ n ∧ k*c+(n-k)*d+e ≤ T := by
  by_cases hk : k≤n
  · rw [and_iff_right hk]
    unfold interval
    rcases lt_trichotomy c d with h|h|h
    · have cost := price (e:=e) (Nat.sub_le n k) h.le
      rw [Nat.sub_sub_self hk,add_comm ((n-k)*d)] at cost
      rw [min_eq_left h.le,if_neg (not_lt.mpr h.le),if_pos h,cost]
      by_cases bad : T<n*c+e
      · rw [if_pos bad]
        omega
      · rw [if_neg bad]
        have div := Nat.le_div_iff_mul_le (x:=n-k) (y:=T-(n*c+e))
          (Nat.sub_pos_of_lt h)
        omega
    · subst d
      have cost := price (c:=c) (d:=c) (e:=e) hk le_rfl
      simp only [Nat.sub_self,mul_zero,zero_add] at cost
      rw [cost,min_self,if_neg (lt_irrefl c),if_neg (lt_irrefl c)]
      split <;> omega
    · have cost := price (e:=e) hk h.le
      rw [min_eq_right h.le,if_pos h,cost]
      by_cases bad : T<n*d+e
      · rw [if_pos bad]
        omega
      · rw [if_neg bad]
        have div := Nat.le_div_iff_mul_le (x:=k) (y:=T-(n*d+e))
          (Nat.sub_pos_of_lt h)
        omega
  · have upper : (interval n c d e T).2 ≤ n := by
      unfold interval
      split_ifs <;> omega
    omega

/-- An arbitrary family of such intervals, including infinite families,
has an admissible split whenever every pair has one. -/
theorem pairwise {ι : Type} (test : ι → Prop) (I : ι → ℕ × ℕ)
    (base : ∃ i, test i) (ub : ∀ i, test i → (I i).2 ≤ n)
    (pairs : ∀ i j, test i → test j → (I i).1 ≤ (I j).2) :
    ∃ k : ℕ, k≤n ∧ ∀ i, test i → (I i).1≤k ∧ k≤(I i).2 := by
  classical
  let P (k : ℕ) := ∃ i, test i ∧ (I i).1=k
  let k := Nat.findGreatest P n
  have fits (i) (hi : test i) : (I i).1≤n := (pairs i i hi hi).trans (ub i hi)
  obtain ⟨z,hz⟩ := base
  have best : P k := Nat.findGreatest_spec (fits z hz) ⟨z,hz,rfl⟩
  obtain ⟨j,hj,e⟩ := best
  refine ⟨k,Nat.findGreatest_le _,?_⟩
  intro i hi
  exact ⟨Nat.le_findGreatest (fits i hi) (show P (I i).1 from ⟨i,hi,rfl⟩),
    e ▸ pairs j i hj hi⟩

#print axioms interval_iff
#print axioms pairwise
end PalletLoading.Support
