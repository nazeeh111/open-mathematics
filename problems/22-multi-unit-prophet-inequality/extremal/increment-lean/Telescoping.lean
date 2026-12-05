import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Increment

open scoped BigOperators

/-- The Bellman marginal difference gives the local weighted error identity.
Here r is the number of rejections remaining at the parent vertex. -/
theorem bellmanLocal (r α gNext g gLess dNew dOld GNew GOld : ℝ)
    (hNext : gNext = GNew) (hOld : g = GOld)
    (hMarginal : dNew - dOld = g - gLess) :
    r * gNext - ((1 - α) * ((r - 1) * g) + α * (r * gLess)) -
      (1 - α) * g =
      r * (GNew - GOld + α * (dNew - dOld)) := by
  rw [hMarginal, ← hNext, ← hOld]
  ring

section Flow

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (x H : ℕ → S → ℝ) (α : ℕ → S → ℝ)
  (reject accept : ℕ → S → S)

def pairing (i : ℕ) : ℝ := ∑ s, x i s * H i s

def expectedNext (i : ℕ) (s : S) : ℝ :=
  (1 - α i s) * H (i + 1) (reject i s) + α i s * H (i + 1) (accept i s)

theorem pairing_next (i : ℕ)
    (push : ∀ v, x (i + 1) v = ∑ s, x i s *
      ((if reject i s = v then 1 - α i s else 0) +
       (if accept i s = v then α i s else 0))) :
    pairing x H (i + 1) = ∑ s, x i s * expectedNext H α reject accept i s := by
  unfold pairing expectedNext
  simp_rw [push, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul]
  simp [eq_comm]

/-- Local equalities telescope under any horizon-layer accept/reject flow. -/
theorem telescope (N : ℕ) (reward error : ℕ → S → ℝ)
    (push : ∀ i < N, ∀ v, x (i + 1) v = ∑ s, x i s *
      ((if reject i s = v then 1 - α i s else 0) +
       (if accept i s = v then α i s else 0)))
    (local_eq : ∀ i < N, ∀ s,
      H i s - expectedNext H α reject accept i s = reward i s + error i s) :
    (∑ i ∈ Finset.range N, ∑ s, x i s * (reward i s + error i s)) =
      pairing x H 0 - pairing x H N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have previous := ih (fun i hi => push i (Nat.lt.step hi))
      (fun i hi => local_eq i (Nat.lt.step hi))
    rw [Finset.sum_range_succ, previous]
    have step_eq :
        (∑ s, x n s * (reward n s + error n s)) =
          pairing x H n - pairing x H (n + 1) := by
      rw [pairing_next x H α reject accept n (push n (Nat.lt_succ_self n))]
      unfold pairing
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      rw [← local_eq n (Nat.lt_succ_self n), mul_sub]
    rw [step_eq]
    ring

/-- Accumulated weighted Bellman errors as root potential minus rejection rewards.
The local hypothesis also covers boundary vertices, where the designated error is zero. -/
theorem bellmanTelescope (N : ℕ) (root : S)
    (reward rejections error : ℕ → S → ℝ)
    (push : ∀ i < N, ∀ v, x (i + 1) v = ∑ s, x i s *
      ((if reject i s = v then 1 - α i s else 0) +
       (if accept i s = v then α i s else 0)))
    (local_eq : ∀ i < N, ∀ s,
      H i s - expectedNext H α reject accept i s =
        reward i s + rejections i s * error i s)
    (initial : ∀ s, x 0 s = if s = root then 1 else 0)
    (terminal : ∀ s, H N s = 0) :
    H 0 root - (∑ i ∈ Finset.range N, ∑ s, x i s * reward i s) =
      ∑ i ∈ Finset.range N, ∑ s, x i s * (rejections i s * error i s) := by
  have total := telescope x H α reject accept N reward
    (fun i s => rejections i s * error i s) push local_eq
  simp_rw [mul_add, Finset.sum_add_distrib] at total
  have initialPairing : pairing x H 0 = H 0 root := by
    simp [pairing, initial, ite_mul]
  have terminalPairing : pairing x H N = 0 := by
    simp [pairing, terminal]
  rw [initialPairing, terminalPairing, sub_zero] at total
  rw [← total]
  ring

end Flow

end Increment
