import Prophet58.MarginBox
import Prophet58.LedgerMath
import Prophet58.AffineMargin
import Prophet58.ReachMono

/-! From the scalar checks at the corner to the allowance throughout a box. -/
namespace Prophet58.Margin
noncomputable section
open Affine Real
set_option maxHeartbeats 1200000

def Box.amount (x : Box) : ℝ := (x.total:ℝ)/Ledger.S

theorem Box.bounds {k M : ℕ} {x : Box} (inside : InBox k M x) (ok : x.test = true) :
    x.amount ≤ allowed k M ∧ (x.lower:ℝ)/Ledger.S ≤ Ledger.cornerValue x.l x.m := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨l,m⟩,scale⟩,rate⟩,price⟩ := ok
  refine ⟨?_,Ledger.corner_le (x := x.price) (by omega) price⟩
  have rounding : x.amount ≤ (x.units:ℝ)/Grid.S := by
    unfold amount
    rw [div_le_div_iff₀ Ledger.S_pos (by norm_num [Grid.S])]
    exact_mod_cast scale
  refine rounding.trans ((Grid.margin_bound (by omega) (by omega) rate).trans ?_)
  apply Reach.allowed_rectangle
  · exact_mod_cast (show 4 ≤ x.l by omega)
  · exact_mod_cast (show 4 ≤ x.m by omega)
  · exact_mod_cast inside.1
  · exact_mod_cast inside.2.2.1

private theorem corner_eq {K M : ℝ} (hk : 0 < K) (hm : 0 < M) :
    (15250*K*M*(K+M)-(1500*M*M+10000*K*M+10300*K*K))*size K M+11750*K*M*M =
      (Moment.estimate K M-3/20000*size K M)*(100000*K*M*(K+M)) := by
  let D := size K M
  change (15250*K*M*(K+M)-(1500*M*M+10000*K*M+10300*K*K))*D+11750*K*M*M =
    (D*Moment.target (D/M) (D/K)-3/20000*D)*(100000*K*M*(K+M))
  have eq : D^2*(K+M)=K*M := size_sq hk hm
  unfold Moment.target
  field_simp
  linarith only [congrArg
    (fun u : ℝ => u*K^3*M^2*(11750*K*M*M-D*(1500*M*M+10000*K*M+10300*K*K))) eq]

theorem Box.corner {x : Box} (ok : x.test = true) :
    Ledger.cornerValue x.l x.m =
      Moment.estimate x.l x.m-3/20000*size x.l x.m := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨l,m⟩,_⟩,_⟩,price⟩ := ok
  have t : Ledger.tau x.l = 0 := by
    simp [Ledger.tau,show x.l ≠ 1 by omega,show x.l ≠ 2 by omega]
  have hl : 0 < x.l := by omega
  have hm : 0 < x.m := by omega
  have ne := Nat.ne_of_gt hl
  simp only [Ledger.corner,Box.price,ne,if_false,Bool.and_eq_true,decide_eq_true_eq] at price
  have r := price.1
  unfold Ledger.A at r
  rw [t,Nat.sub_zero] at r
  have u : 1500*x.m*x.m+10000*x.l*x.m+10300*x.l*x.l ≤ 15250*x.l*x.m*(x.l+x.m) := by omega
  rw [Ledger.cornerValue,if_neg ne,div_eq_iff (by unfold Ledger.denom;positivity : (Ledger.denom x.l x.m:ℝ) ≠ 0)]
  unfold Ledger.A Ledger.B Ledger.denom
  rw [t,Nat.sub_zero,Nat.cast_sub u]
  push_cast
  have h := corner_eq (Nat.cast_pos.mpr hl) (Nat.cast_pos.mpr hm)
  simpa only [mul_comm,mul_left_comm,mul_assoc,size] using h

end
end Prophet58.Margin
