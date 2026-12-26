import Direct.EdgeGateReceipt
import Direct.EdgeGatePeak

/-! Largest price from first-probe choices and the large-child reserve. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

set_option exponentiation.threshold 1024
variable {Y : Type} [DecidableEq Y] {A S Z O H : Finset Y}
    {N : Y → Finset Y} {k b w : Y → ℕ} {e n m C : ℕ}

theorem Receipt.peak (r : Receipt N A S Z O k b e)
    (walk : Track H b n w m (Z.card-1)) (inside : S ⊆ H)
    (done : ∀ i ∈ S, w i = 1) (last : 1 ≤ m)
    (large : 2 ≤ n) (space : n^512 ≤ C)
    (saved : ∀ i ∈ H, n < 2*b i → 2^(k i+260) ≤ C) :
    2^(e+253) ≤ C := by
  let B := ∏ i ∈ S, b i
  have c := walk.collect inside done
  have d : B * 2^(Z.card-1) ≤ n := by
    simpa [B] using (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B last)).trans c
  have fits : B ≤ n := by
    have u := Nat.mul_le_mul_left B (show 1 ≤ 2^(Z.card-1) from
      Nat.one_le_pow _ _ (by decide))
    simpa using u.trans d
  have pay : B * 2^Z.card ≤ 2*n := by
    calc
      _ ≤ B * 2^((Z.card-1)+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 * (B * 2^(Z.card-1)) := by rw [pow_succ, ← mul_assoc, mul_comm _ 2]
      _ ≤ _ := Nat.mul_le_mul_left _ d
  by_cases h : 2 ≤ S.card ∨ 2*B ≤ n
  · exact (ordinary r.paid pay fits h).trans space
  push_neg at h
  have a : S.card ≠ 0 := by
    intro t
    have u : B = 1 := by simp [B, card_eq_zero.mp t]
    omega
  obtain ⟨i,si⟩ := card_eq_one.mp (by omega : S.card = 1)
  have eq : B = b i := by simp [B,si]
  have p := saved i (inside (si ▸ mem_singleton_self i : i ∈ S)) (by omega)
  refine giant (by omega : 2*B > n) pay (k i) p ?_
  simpa [si] using r.units

end Direct.GraphGate
