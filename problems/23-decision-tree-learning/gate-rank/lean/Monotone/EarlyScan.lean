import Monotone.FailureCover

/-! Charge early high requests even after further restrictions. A
row may be redundant. It still forces the answer if set to one. -/
namespace CubeTree.Early
open Finset PairLift
variable {I J H : Type} [DecidableEq I] [DecidableEq J]

def covered (t : Test I J) (R : H → Finset I) :=
  ∀ j (x : I → Bool) y, (∀ i ∈ R j, x i = true) → run x y t = true

theorem hit (t : Test I J) (R : H → Finset I) (h : covered t R)
    (x : I → Bool) (zero : (play x (initial t)).v = false) (j : H) :
    ∃ i ∈ (play x (initial t)).asked, i ∈ R j := by
  let L := play x (initial t)
  have cx : Sound t (fun _ _ => false) ∅ x L :=
    sound t _ _ x (by simp [closedPairs])
  by_contra! no
  let u := fun i => if i ∈ R j then true else x i
  have agree (i : I) (hi : i ∈ L.asked) : u i = x i := by simp [u,no i hi]
  have eq := cx.correct u L.assignment agree (fun _ _ => rfl)
  have on := h j u L.assignment (fun i hi => by simp [u,hi])
  exact Bool.noConfusion (on.symm.trans (eq.trans zero))

theorem rows [DecidableEq H] (t : Test I J) (R : H → Finset I)
    (h : covered t R) (A : Finset H) (D : ℕ)
    (freq : ∀ i, (A.filter fun j => i ∈ R j).card ≤ D)
    (x : I → Bool) (off : (play x (initial t)).v = false)
    (w : I → ℕ) (pos : ∀ i, 1 ≤ w i)
    (P : Finset I) (sub : P ⊆ (play x (initial t)).asked) :
    A.card ≤ D * ((worst w t - ∑ i ∈ P, w i) + P.card) := by
  let L := play x (initial t)
  let col := fun i => A.filter fun j => i ∈ R j
  have u : A ⊆ L.asked.biUnion col := by
    intro j hj
    obtain ⟨i,hi,use⟩ := hit t R h x off j
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,use⟩⟩
  have bd : (∑ i ∈ L.asked, w i) + L.seen.card ≤ worst w t := by
    simpa only [card_empty,Nat.zero_add] using bill t (fun _ _ => false) ∅ x w
  have extra := account w pos P L.asked sub
  have num : L.asked.card ≤ (worst w t - ∑ i ∈ P, w i) + P.card := by omega
  calc
    _ ≤ (L.asked.biUnion col).card := card_le_card u
    _ ≤ ∑ i ∈ L.asked, (col i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ L.asked, D := sum_le_sum fun i _ => freq i
    _ = D*L.asked.card := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left D num

theorem paid {A U : ℕ} (b D k q : ℕ) (cost : U ≤ b^2*A)
    (reserve : A ≤ D*(q+k)) : U ≤ b^2*D*(q+k) := by
  rw [Nat.mul_assoc]
  exact cost.trans (Nat.mul_le_mul_left _ reserve)

theorem leaves (J d s : ℕ) (prev : s ≤ 6^((J+1)*2^d-J)) :
    6^J*s^2 ≤ 6^((J+1)*2^(d+1)-J) := by
  have pos : 0 < 2^d := Nat.pow_pos (by decide)
  have bound : J+1 ≤ (J+1)*2^d := by
    simpa using Nat.mul_le_mul_left (J+1) (show 1 ≤ 2^d from pos)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prev 2)).trans ?_
  rw [← pow_mul,← pow_add,pow_succ 2 d,← Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end CubeTree.Early
