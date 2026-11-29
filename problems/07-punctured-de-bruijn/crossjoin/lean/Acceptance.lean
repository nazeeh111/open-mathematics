import EdgePairing

open Golomb.CrossJoin

example (N a b c d : Int) (odd : N % 2 = 1)
    (ab : ¬ N ∣ a-b) (ac : ¬ N ∣ a-c) (ad : ¬ N ∣ a-d)
    (bc : ¬ N ∣ b-c) (bd : ¬ N ∣ b-d) (cd : ¬ N ∣ c-d)
    (pairing : EdgePairing N a b c d) :
    (N ∣ 7*(a-b)) ∧ (N ∣ 7*(a-c)) ∧ (N ∣ 7*(a-d)) :=
  sevenCosetOfEdgePairing N a b c d odd ab ac ad bc bd cd pairing

example (N a b c d : Int) (odd : N % 2 = 1)
    (ab : ¬ N ∣ a-b) (ac : ¬ N ∣ a-c) (ad : ¬ N ∣ a-d)
    (bc : ¬ N ∣ b-c) (bd : ¬ N ∣ b-d) (cd : ¬ N ∣ c-d)
    (pairing : EdgePairing N a b c d) : 7 ∣ N :=
  sevenDividesOfEdgePairing N a b c d odd ab ac ad bc bd cd pairing

example : EdgePairing 7 0 1 2 4 := by
  unfold EdgePairing SameLength
  right; right; right; right; right; right; right; right; left
  exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inr (by omega)⟩

#print axioms Golomb.CrossJoin.sevenCosetOfEdgePairing
#print axioms Golomb.CrossJoin.sevenDividesOfEdgePairing

example (n : Nat) (h : 7 ∣ 2^n-1) : 3 ∣ n :=
  threeDividesOfSevenDividesMersenne n h
