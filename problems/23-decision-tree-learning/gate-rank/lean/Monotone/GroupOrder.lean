import Monotone.Transcript

/-! A certificate for all fixed orders. A selected direction can be
exchanged for an absent one. The arithmetic also includes the truncated
prediction estimate and the conversion to explicit leaf counts. -/
namespace CubeTree.GroupOrder
open Finset

section Exchange
variable {I : Type} [DecidableEq I]

/-- Exchange one direction for an unused one. If x is the removed
direction, y records its replacement and identifies the inverse. -/
theorem replace (J : Finset I) (x y : I) (hx : x ∈ J) (hy : y ∉ J) :
    let S := insert y (J.erase x)
    S.card = J.card ∧ x ∉ S ∧ y ∈ S ∧ insert x (S.erase y) = J := by
  dsimp
  have off : y ∉ J.erase x := fun h => hy (mem_of_mem_erase h)
  have ne : x ≠ y := by
    rintro rfl
    exact hy hx
  refine ⟨?_,by simp [ne],by simp,?_⟩
  · rw [card_insert_of_not_mem off, card_erase_add_one hx]
  rw [erase_insert off, insert_erase hx]

theorem weight (J : Finset I) (x y : I) (w : I → ℚ)
    (hx : x ∈ J) (hy : y ∉ J) :
    (∏ i ∈ J, w i) * w y = (∏ i ∈ insert y (J.erase x), w i) * w x := by
  have off : y ∉ J.erase x := fun h => hy (mem_of_mem_erase h)
  rw [prod_insert off, ← mul_prod_erase J w hx]
  ring
end Exchange

/-- Total mass of the sets of either kind, with the maximum number
of preimages L and the upper comparison bound B. -/
theorem omission {missing through L B : ℚ}
    (swap : through ≤ L*B*missing) :
    missing+through ≤ (1+L*B)*missing := by linarith

/-- A martingale difference on a fair raw test. -/
theorem second (s : ℚ) : ((s+1)^2+(s-1)^2)/2 = s^2+1 := by ring

/-- Count the coordinates whose signed sum or probe count is too large. -/
theorem exceptional {I : Type} (T X : Finset I) (p v : I → ℚ)
    (w : ℚ) (sub : X ⊆ T)
    (nn : ∀ i ∈ T, 0 ≤ p i) (vv : ∀ i ∈ T, 0 ≤ v i)
    (either : ∀ i ∈ X, w ≤ 1024*p i ∨ w ≤ 16*v i) :
    X.card*w ≤ 1024*(∑ i ∈ T, p i)+16*(∑ i ∈ T, v i) := by
  have point (i : I) (hi : i ∈ X) : w ≤ 1024*p i+16*v i := by
    have a := nn i (sub hi)
    have b := vv i (sub hi)
    rcases either i hi with h|h <;> linarith
  calc
    _ = ∑ _i ∈ X, w := by simp
    _ ≤ ∑ i ∈ X, (1024*p i+16*v i) := sum_le_sum point
    _ ≤ ∑ i ∈ T, (1024*p i+16*v i) := by
      exact sum_le_sum_of_subset_of_nonneg sub fun i hi _ =>
        add_nonneg (mul_nonneg (by norm_num) (nn i hi)) (mul_nonneg (by norm_num) (vv i hi))
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]

theorem tail {err stop rare : ℚ}
    (loss : 1/32 ≤ err + stop + rare)
    (good : err ≤ 1/128) (small : rare ≤ 1/128) :
    1/64 ≤ stop := by linarith

theorem leaves {U T L : ℕ} (ht : T ≤ U)
    (mass : 2^U ≤ 64 * L * 2^(U-T)) : 2^T ≤ 64*L := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 2 by decide) : 0 < 2^(U-T))
  rw [← pow_add, Nat.add_sub_of_le ht]
  exact mass

end CubeTree.GroupOrder
