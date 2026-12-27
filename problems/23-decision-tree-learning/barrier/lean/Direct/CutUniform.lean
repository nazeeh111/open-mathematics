import Direct.CutConstants

/-! Uniform error from finite tables with a prescribed accuracy. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I] [Fintype I]

/-- With these finite statistics the conclusion has no structural side
condition on the target beyond a fresh rank-r comparison tree. -/
theorem rank_error {w : I → ℕ} {W : Scores I} {k q l r d T : ℕ}
    (hd : d = 3*(r+l)) (ht : T = 32*d) (pd : 0 < d)
    (pk : 0 < k) (pq : 0 < q)
    (denom : 32 * 2^d * 2^l * profile T r * q = k * space I)
    (t : Budget.Tree I) (fr : t.fresh) (b : t.rank ≤ r)
    (ok : estimates w t.read k q)
    (lab : accurate W t.read k (8*profile T r*q) d (head w q) Set.univ) :
    (head w q).card < profile T r ∧
    ∃ u : Budget.Tree I,
      search (decideLeaf W (8*profile T r*q)) d (head w q) Set.univ r = some u ∧
      u.fresh ∧ u.only (· ∈ head w q) ∧ u.rank ≤ r ∧ u.depth (fun _ => 1) ≤ d ∧
      2^l * err t.read u.read Set.univ ≤ 2 * space I := by
  have small := tail_small (tail_nums hd ht pd) pq denom
  have cover : profile T r * (3*q) + q ≤ 8*profile T r*q := by
    have aux := Nat.mul_le_mul_right q (profile_pos T r)
    rw [one_mul] at aux
    rw [Nat.mul_left_comm (profile T r) 3, Nat.mul_assoc 8]
    omega
  obtain ⟨bound,u,ret,fresh,names,rank,depth,loss⟩ :=
    screened T r t fr b pk small cover ok lab
  refine ⟨bound,u,ret,fresh,names,rank,depth,?_⟩
  apply loss_nums loss (cutoff_nums hd) pk (by positivity) _ (by positivity)
  rw [←denom]
  ring

end Direct.Cut
