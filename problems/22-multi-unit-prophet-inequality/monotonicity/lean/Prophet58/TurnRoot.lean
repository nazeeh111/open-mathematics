import Prophet58.TurnWalk
import Prophet58.Calibrated

/-! Supply, a tilted payoff and the true infimum at the same horizon. -/
namespace Prophet58.Turn
noncomputable section
open Threshold Band
set_option maxHeartbeats 1500000

variable {m p d e z x y h : ℕ} {ts : List Tile}

def ceiling (m h : ℕ) := real h+error (m+1)
def floorPay (m h y z d e : ℕ) :=
  real h*real y-error (m+1)-tol-real z*bias d e-
  (2*((m:ℝ)+1)+1)*(3/10^15)*(m+3:ℝ)

theorem control (hc : check m p d e z x y h ts = true) (he : |bias d e| ≤ 1) :
    (∀ A : Maximizer 1 m, supply 1 m A.f ≤ ceiling m h) ∧
    floorPay m h y z d e ≤ supply 1 m (minor d ts) ∧
    ∀ u : ℕ, Bound u d e ts 2 (m+1) (real y) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hd,hl⟩,hs⟩,hs'⟩,r⟩ := hc
  have ax : ∀ v ∈ ts.filter lastSlot, v ∈ ts :=
    fun _ h => (List.mem_filter.mp h).1
  have ay : ∀ v ∈ ts.filter firstSlot, v ∈ ts :=
    fun _ h => (List.mem_filter.mp h).1
  refine ⟨?_,?_,fun u => (Turn.table (r₀:=u) r ax ay).2⟩
  · intro A
    have a := Turn.payment_upper A r le_rfl
    rw [sum_eq hs m A.cont,credit,amount_zero,zero_mul,zero_add,A.root,
      mul_one,amount_root] at a
    exact a
  · have cf : Continuous (fun q => minor d ts q + shift ts) :=
      (minor_cont _ _).add continuous_const
    have a := Turn.payment_lower cf r hd he
      (Turn.allowance hs' (List.mem_append_right _ List.mem_cons_self))
      (fun v hv => Turn.allowance hs' (List.mem_append_left _ (ax v hv)))
      (fun v hv => Turn.allowance hs' (List.mem_append_left _ (ay v hv)))
    rw [sum_eq hs m cf,credit,amount_zero,zero_mul,zero_add,amount_root] at a
    change real h * real y ≤ supply 1 m (minor d ts + fun _ => shift ts) +
      error (m+1) + tol + real z*bias d e at a
    rw [supply_add _ _ (minor_cont d ts) continuous_const,supply_const,
        shift,hl] at a
    push_cast at a
    unfold floorPay
    linarith only [a]

theorem calibrated (C : Calibration 1 m)
    (hc : check (m+1) p d e z x y h ts = true) (he : |bias d e| ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hh : r*ceiling (m+1) h ≤ 1)
    (hq : 0 ≤ floorPay (m+1) h y z d e) :
    r*floorPay (m+1) h y z d e + bias d e*late C.t ≤ real y := by
  obtain ⟨f,l,b⟩ := control hc he
  obtain ⟨A⟩ := maximizer 1 (m+1)
  have s : r ≤ val (1+1) (1+m+3) := by
    rw [show 1+m+3=1+(m+1)+2 by omega,A.sharp,← one_div,le_div_iff₀ A.fee_pos]
    exact (mul_le_mul_of_nonneg_left (f A) hr).trans hh
  have z := b m C.fit C.allocated
  rw [C.pool _ (minor_cont d ts),← supplied] at z
  exact (add_le_add (mul_le_mul s l hq (hr.trans s)) le_rfl).trans z

end
end Prophet58.Turn
