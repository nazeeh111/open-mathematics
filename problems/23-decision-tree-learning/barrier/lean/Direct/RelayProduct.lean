import Direct.PilotBranch

/-! Separating a set of upper positions from irrelevant upper requests. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {S D J : Finset I}
  {V r q a t : ℕ} {w : I → ℕ}

/-- Upper data positions within a particular support. -/
def upper (w : I → ℕ) (S : Finset I) (t : ℕ) :=
  S.filter fun i => t < w i

theorem rest (clean : ∀ i ∈ S, w i ≤ 2^a ∨ t < w i)
    (defJ : J = upper w S t) :
    ∀ i ∈ S \ J, w i ≤ 2^a := by
  intro i hi
  obtain ⟨p,e⟩ := mem_sdiff.mp hi
  rw [defJ] at e
  exact (clean i p).resolve_right (fun h => e (mem_filter.mpr ⟨p,h⟩))

theorem bill (few : S.card ≤ r) (sub : J ⊆ S)
    (other : ∀ i ∈ S \ J, w i ≤ 2^a)
    (large : V ≤ 2^q * ∏ i ∈ S, w i) :
    V ≤ 2^(q+r*a) * ∏ i ∈ J, w i := by
  have size := (card_le_card (show S \ J ⊆ S from sdiff_subset)).trans few
  have b : (∏ i ∈ S \ J, w i) ≤ 2^(r*a) := by
    calc
      _ ≤ ∏ _i ∈ S \ J, 2^a := prod_le_prod' other
      _ = 2^((S \ J).card*a) := by rw [prod_const,← pow_mul,mul_comm a]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ size)
  rw [← prod_sdiff sub] at large
  rw [pow_add,mul_assoc]
  exact large.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b))

theorem exclusion (pos : ∀ i, 0 < w i) (small : V ≤ t * ∏ i ∈ J, w i)
    (sub : J ⊆ D) (cap : (∏ i ∈ D, w i) ≤ V) :
    ∀ i ∈ D \ J, w i ≤ t := by
  intro i h
  have m : ∏ i ∈ J, w i > 0 := prod_pos (fun i _ => pos i)
  have a : w i ≤ ∏ j ∈ D \ J, w j := by
    simpa using prod_le_prod_of_subset_of_one_le'
      (f := w) (singleton_subset_iff.mpr h) (fun j _ _ => pos j)
  apply Nat.le_of_mul_le_mul_right _ m
  exact (Nat.mul_le_mul_right _ a).trans ((prod_sdiff sub).le.trans (cap.trans small))

theorem single_set (pos : ∀ i, 0 < w i)
    (small : V ≤ t * ∏ i ∈ J, w i) (sub : J ⊆ D)
    (cap : (∏ i ∈ D, w i) ≤ V) (big : ∀ i ∈ J, t < w i) :
    upper w D t = J := by
  ext i
  rw [upper, mem_filter]
  refine ⟨fun ⟨h,e⟩ => ?_, fun h => ⟨sub h,big i h⟩⟩
  by_contra n
  exact Nat.not_lt_of_le (exclusion pos small sub cap i (mem_sdiff.mpr ⟨h,n⟩)) e

end Direct.Relay
