import Direct.CutQuota

/-! Accurate measurements cannot permit a cheap exit in the protected majority section. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I] [Fintype I]
  {P Q G S M : Finset I} {y z : Word I} {f : Word I → Bool}
  {W : Scores I} {r u d k a : ℕ}

/-- Only accuracy for the measured faces is needed, and only in one
direction. The estimates need not be computed before the face is visited. -/
def safe_scores (W : Scores I) (f : Word I → Bool) (k a m : ℕ) :=
  ∀ (U : Finset I) (x : Word I), U.card ≤ m →
    ∀ b : Bool, k * err f (fun _ => b) (box U x) ≤ W (box U x) b + a

theorem no_easy_vote (m : voting f G M r) (wide : M.card+1 = 2*r)
    (dis : Disjoint M G) (fresh : Disjoint P G) (tiny : G.card ≤ 2)
    (few : P.card + u ≤ r) (low : (P ∩ M).card + u < r)
    (free : Disjoint S P)
    (ok : safe_scores W f k a (r+2))
    (strict : 2^(3*r+1) * (3*a) < k * space I) (y : Word I) :
    barred (decideLeaf W a) S G (box P y) (fun _ => true) u := by
  intro Q sub z bound agree
  have apart : ∀ i ∈ Q, i ∉ P := fun _ l => disjoint_left.mp free (sub l)
  have size : (P ∪ Q).card ≤ r+2 := by
    have p := full_part sub bound
    have q := card_le_card (show S ∩ G ⊆ G from inter_subset_right)
    have w := card_union_le P Q
    omega
  cases e : decideLeaf W a (fixOn (box P y) Q z) with
  | none => rfl
  | some b =>
    have large := large_vote (y := y) m wide dis fresh tiny few low apart bound agree b
    have lower := ok _ (mixer Q y z) size b
    have price := chosen e
    rw [together apart] at large price
    have small : k * err f (fun _ => b) (box (P ∪ Q) (mixer Q y z)) ≤ 3*a := by
      omega
    have contradiction : k * space I ≤ 2^(3*r+1) * (3*a) := by
      apply (Nat.mul_le_mul_left k large).trans
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ small
    exact (not_lt_of_ge contradiction strict).elim

/-- Applied at the first pin and again at any child. The pins in P
may be arbitrary, subject only to the count and the two reserved bits. -/
theorem obstruct (m : voting f G M r) (wide : M.card+1 = 2*r)
    (dis : Disjoint M G) (fresh : Disjoint P G) (tiny : G.card ≤ 2)
    (few : P.card + u ≤ r) (low : (P ∩ M).card + u < r)
    (free : Disjoint S P) (room : u+2 < d)
    (ok : safe_scores W f k a (r+2))
    (strict : 2^(3*r+1) * (3*a) < k * space I) (y : Word I) :
    search (decideLeaf W a) d S (box P y) u = none := by
  refine failed (no_easy_vote m wide dis fresh tiny few low free ok strict y) ?_
  have q := card_le_card (show S ∩ G ⊆ G from inter_subset_right)
  omega

theorem precise_enough (k a N r : ℕ) (unit : 512*2^(3*(r+7))*a = k*N)
    (pos : 0 < a) : 2^(3*r+1) * (3*a) < k*N := by
  have p : 2^(3*r+1) ≤ (2:ℕ)^(3*(r+7)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [←unit, ←Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ pos
  have hp : 0 < (2:ℕ)^(3*(r+7)) := by positivity
  omega

end Direct.Cut
