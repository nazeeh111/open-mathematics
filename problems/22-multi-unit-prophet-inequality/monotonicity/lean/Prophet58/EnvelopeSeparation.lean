import Prophet58.EnvelopeIntervals
import Prophet58.EnvelopeLimit

/-! A reversal at every pair of horizons strictly above capacity.
The same input law works for all outputs satisfying the two bounds. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Threshold

theorem cap_supply (k m M : ℕ) {c r : ℝ} (e : r*(M+1:ℝ)=m+1) :
    supply k M (cap c r) = (k:ℝ)+1+c*((k:ℝ)+m+2) := by
  have w : weight r = (fun _ => r) + (1-r) • (fun x : ℝ => x) := by
    funext x
    simp [weight]
  have cw : Continuous (weight r) := by unfold weight; fun_prop
  have h : supply k M (weight r) = (k:ℝ)+m+2 := by
    rw [w,supply_add k M (f:=fun _ => r) (g:=(1-r) • (fun x : ℝ => x))
      continuous_const (by simp only [Pi.smul_def,smul_eq_mul]; fun_prop),
      supply_mul,linear,supply_const]
    linarith only [e]
  have g : cap c r = (fun x => x) + c • weight r := by
    funext x
    simp [cap]
  rw [g,supply_add k M (f:=fun x => x) (g:=c • weight r) (by fun_prop)
    (by simp only [Pi.smul_def,smul_eq_mul]; exact continuous_const.mul cw),linear,supply_mul,h]

def rate (m M : ℕ) : ℝ := ((m:ℝ)+1)/(M+1:ℝ)
def room (k m M : ℕ) : ℝ :=
  (1-rate m M)/(2*((k:ℝ)+M+2)^2)

variable {k m M : ℕ}

theorem rate_pos (m M : ℕ) : 0 < rate m M := by unfold rate; positivity

theorem rate_lt (h : m < M) : rate m M < 1 := by
  rw [rate,div_lt_iff₀ (by positivity),one_mul]
  linarith only [(Nat.cast_lt.mpr h : (m:ℝ)<M)]

theorem rate_eq (m M : ℕ) : rate m M*(M+1:ℝ)=(m:ℝ)+1 :=
  div_mul_cancel₀ _ (by positivity)

theorem room_pos (k : ℕ) (h : m < M) : 0 < room k m M :=
  div_pos (sub_pos.mpr (rate_lt h)) (by positivity)

theorem room_lt (k m M : ℕ) : room k m M < 1 := by
  have t : 1 ≤ ((k:ℝ)+M+2)^2 := by
    apply one_le_pow₀
    linarith only [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) M]
  rw [room,div_lt_iff₀ (by positivity)]
  linarith only [rate_pos m M,t]

theorem bill_eq (k m M : ℕ) :
    bill (room k m M) (rate m M) (k+1) M =
      (k:ℝ)+m+1+(1-rate m M)/2 := by
  have s : ((k:ℝ)+M+2)^2*room k m M = (1-rate m M)/2 := by
    unfold room
    field_simp
    ring
  rw [bill,Nat.cast_succ]
  rw [show (k:ℝ)+1+M+1=k+M+2 by ring,s]
  linarith only [rate_eq m M]

theorem separation (k : ℕ) (h : m < M) (d : Mass)
    (high : (k:ℝ)+1+d.c*((k:ℝ)+m+2-fee k M (room k m M))
      < prophet d.law (k+m+2) (k+1))
    {F : Law} (f : mean F = 1)
    (e : prophet F (k+M+2) (k+1) = prophet d.law (k+m+2) (k+1))
    (w : ∀ x ∈ unit, integrated F x ≤ cap d.c (rate m M) x) :
    online d.law (k+m+2) (k+1) + d.c*(1-rate m M)/2 ≤
      online F (k+M+2) (k+1) := by
  have act : supply k M (cap d.c (rate m M)) <
      prophet F (k+M+2) (k+1)+d.c*fee k M (room k m M) := by
    rw [e,cap_supply k m M (rate_eq m M)]
    linarith only [high]
  obtain ⟨⟨p,hp,ph,lo⟩,⟨q,hq,qt,hi⟩⟩ :=
    actions k M (rate_pos m M).le (rate_lt h).le d.pos w act
  have z := run f (room_pos k h).le d.pos.le (rate_lt h).le hp ph hq qt lo hi k M
  rw [bill_eq,show k+1+M+1=k+M+2 by omega] at z
  have short := d.high (k+m+1) (k+1)
  push_cast at short
  linarith only [short,z]

theorem obstruction (k : ℕ) (h : m < M) {δ : ℝ} (hd : 0 < δ) :
    ∃ d : Mass, d.c < δ ∧ mean d.law = 1 ∧
      ∀ F : Law, mean F = 1 →
        prophet F (k+M+2) (k+1) = prophet d.law (k+m+2) (k+1) →
        (∀ x ∈ unit, integrated F x ≤ cap d.c (rate m M) x) →
        online d.law (k+m+2) (k+1) + d.c*(1-rate m M)/2 ≤
          online F (k+M+2) (k+1) := by
  obtain ⟨d,small,high⟩ := near k m (fee_pos k M (room_pos k h) (room_lt k m M)) hd
  exact ⟨d,small,d.mean_one,fun F f e w => separation k h d high f e w⟩

end
end Prophet58.CurveTransfer
