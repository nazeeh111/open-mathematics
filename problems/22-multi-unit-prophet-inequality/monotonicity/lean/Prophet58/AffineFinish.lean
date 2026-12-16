import Prophet58.AffineSpan
import Prophet58.BulkLimit
import Prophet58.Seed

/-! Translate to the original probability space at adjacent horizons
and sum the resulting lower bounds over an arbitrary finite interval. -/
namespace Prophet58.Affine
noncomputable section
open Real
variable {k T N : ℕ}

theorem original (hk : 1 ≤ k) (hn : k ≤ T) (h : Drop k (T+1-k)) :
    5/2*requested k T < IID.ratioInf k T - IID.ratioInf k (T+1) := by
  rw [IID.original hn,IID.original (by omega : k ≤ T+1)]
  have b : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
  have m : 0 < (T:ℝ)+1-k := by linarith only [(Nat.cast_le (α := ℝ)).mpr hn]
  unfold Drop size at h
  rw [Nat.add_sub_of_le (by omega : k ≤ T+1),Nat.add_sub_cancel,
    Nat.cast_sub (by omega : k ≤ T+1),Nat.cast_succ,
    show (k:ℝ)+(T+1-k)=T+1 by ring,add_sub_cancel_right] at h
  rw [requested,units m (by positivity) b]
  convert h using 1
  field_simp
  ring

theorem scale_gap (h : 5/2*requested k T < IID.ratioInf k T-IID.ratioInf k (T+1)) :
    1/(400*(T:ℝ))*√(k/(((T:ℝ)+1)*((T:ℝ)+1-k))) <
      IID.ratioInf k T - IID.ratioInf k (T+1) := by
  unfold requested at h
  convert h using 1
  ring

theorem segment (hk : 1 ≤ k) (hn : k ≤ T) (ht : T < N)
    (h : ∀ n, T ≤ n → n < N →
      5/2*requested k n < IID.ratioInf k n-IID.ratioInf k (n+1)) :
    (Bulk.bonus k T-Bulk.bonus k N)/2 < IID.ratioInf k T-IID.ratioInf k N := by
  change T+1 ≤ N at ht
  induction N, ht using Nat.le_induction with
  | base =>
    linarith only [Bulk.increment_bound hk hn,h T le_rfl (Nat.lt_succ_self _)]
  | succ n lt ih =>
    have a : T ≤ n := Nat.le_of_lt lt
    have b := ih (fun i l u => h _ l (Nat.lt_succ_of_lt u))
    linarith only [b,Bulk.increment_bound hk (hn.trans a),h n a (Nat.lt_succ_self _)]

end
end Prophet58.Affine
