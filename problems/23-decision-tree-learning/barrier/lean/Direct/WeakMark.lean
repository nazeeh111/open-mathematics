import Direct.WeakInner

/-! Greedy marking of blocks with high rank loss and scaling of the sign sum. -/

open Finset Direct.Coding
open scoped Classical
noncomputable section
namespace Direct.Weak
set_option maxHeartbeats 1900000

variable {B : Type} [Fintype B]

/-- Every increment on at most q new blocks after marking has low density. -/
def sparse (r : Finset B → ℕ) (s q : ℕ) (M : Finset B) : Prop :=
  ∀ T : Finset B, Disjoint M T → T.Nonempty → T.card ≤ q →
    r (M ∪ T) < r M + s * T.card

def profitable (r : Finset B → ℕ) (s : ℕ) (M : Finset B) :=
  s * M.card ≤ r M

omit [Fintype B] in
theorem still_profitable {r : Finset B → ℕ} {s : ℕ} {M T : Finset B}
    (h : profitable r s M) (hd : Disjoint M T)
    (hp : r M + s*T.card ≤ r (M ∪ T)) : profitable r s (M ∪ T) := by
  unfold profitable at *
  rw [card_union_of_disjoint hd,mul_add]
  omega

/-- Iteration of any improving move either has already stopped or grows.
Its depth is bounded by the number of available blocks. -/
theorem mark_loop (r : Finset B → ℕ) (s q : ℕ) (M : Finset B) (h : profitable r s M) :
    ∃ N, M ⊆ N ∧ profitable r s N ∧ sparse r s q N ∧ N.card ≤ Fintype.card B := by
  by_cases ok : sparse r s q M
  · exact ⟨M,Subset.rfl,h,ok,card_le_univ _⟩
  unfold sparse at ok
  push_neg at ok
  obtain ⟨T,hd,hT,-,hstep⟩ := ok
  have grow : M.card < (M ∪ T).card := by
    rw [card_union_of_disjoint hd]
    have := card_pos.mpr hT
    omega
  obtain ⟨N,hs,hp,ht⟩ := mark_loop r s q (M ∪ T) (still_profitable h hd hstep)
  exact ⟨N,Subset.trans subset_union_left hs,hp,ht⟩
termination_by Fintype.card B - M.card
decreasing_by
  have hc := card_le_univ (M ∪ T)
  omega

theorem mark {r : Finset B → ℕ} {c : ℕ} (s q : ℕ)
    (hc : ∀ U, r U ≤ c) :
    ∃ M, s * M.card ≤ c ∧ sparse r s q M := by
  obtain ⟨M,-,hp,h,-⟩ := mark_loop r s q ∅ (by simp [profitable])
  exact ⟨M,le_trans hp (hc M),h⟩

omit [Fintype B] in
/-- From the raw unnormalized character bound and the exact number of points
in the projection onto the remaining pairs, obtain the weighted estimate.
There are 2s pairs per output and 4s raw coordinates. -/
theorem character_scale {r : Finset B → ℕ} {q s : ℕ} {M T : Finset B}
    (hs : sparse r s q M) (hd : Disjoint M T) (hT : T.Nonempty) (hq : T.card ≤ q)
    (E : List (Aff (2 * s * T.card))) (a : Aff (2 * s * T.card)) :
    |count E a| * (2:ℤ)^(s*T.card) ≤ (2:ℤ)^(4*s*T.card - (r (M ∪ T) - r M)) := by
  have h := hs T hd hT hq
  apply le_trans (mul_le_mul_of_nonneg_right (restricted E a) (by positivity))
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  simp only [mul_assoc] at *
  omega


theorem mark_all {r : Finset B → ℕ} {c : ℕ} (s : ℕ) (hc : ∀ U, r U ≤ c) :
    ∃ M, s * M.card ≤ c ∧ ∀ T : Finset B, Disjoint M T → T.Nonempty →
      r (M ∪ T) < r M + s * T.card := by
  obtain ⟨M,b,h⟩ := mark s (Fintype.card B) hc
  exact ⟨M,b,fun T hd hn => h T hd hn (card_le_univ _)⟩

end Direct.Weak
