import Prophet58.ChannelYoung
import Prophet58.ChannelSound

/-! Normalize the comparisons of integers. The price inequalities
are common to every cell of a slab. -/
namespace Prophet58.Channel
noncomputable section
open Form
set_option maxHeartbeats 1600000

namespace Band

def scaleX (b : Band) : ℝ := b.R*(U:ℝ)
def ratio (b : Band) : ℝ := (b.numer:ℝ)/b.denom
def quantity (b : Band) : ℝ := 6*S*S*(b.denom:ℝ)

variable {b : Band} {d : Slab} {q y : Form} {p c i : ℕ}
variable {Q Y : ℕ → ℝ} {prices : Prices}

theorem ratio_identity (b : Band) :
    b.ratio*(b.denom:ℝ) = b.numer ∨ b.denom = 0 := by
  rcases eq_or_ne b.denom 0 with h | h
  · exact Or.inr h
  · exact Or.inl (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h))

theorem den_eq (b : Band) : (b.den:ℝ) = b.quantity*b.scaleX := by
  simp only [den,Nat.cast_mul,Nat.cast_ofNat,quantity,scaleX]
  ring

theorem den_pos (h : 0 < b.low) (h' : b.low ≤ b.high) : 0 < (b.denom:ℝ) := by
  have hh : 0 < b.high := h.trans_le h'
  unfold denom
  push_cast
  positivity

theorem quantity_pos (h : 0 < (b.denom:ℝ)) : 0 < b.quantity := by
  have s := S_pos
  unfold quantity
  positivity

theorem scale_pos (h : 0 < b.R) : 0 < b.scaleX :=
  mul_pos (Nat.cast_pos.mpr h) U_pos

theorem normalized {L V : ℝ} (hs : 0 < b.scaleX) (hd : 0 < b.quantity)
    (hw : 0 < (d.width:ℝ))
    (e : d.width*(p:ℝ)*(b.quantity*L) ≤
      (P:ℝ)*T*S*S*b.denom * (6*d.width/T*V) + d.width*b.den*c) :
    Line (L/b.scaleX) (V/b.scaleX) p c := by
  have eq : (P:ℝ)*T*S*S*b.denom * (6*d.width/T*V) =
      (d.width:ℝ)*b.quantity*P*V := by
    rw [quantity,
      show (P:ℝ)*T*S*S*b.denom*(6*d.width/T*V) =
        (T:ℝ)*(6*d.width/T)*(P*S*S*(b.denom:ℝ)*V) by ring,
      mul_div_cancel₀ _ T_pos.ne']
    ring
  rw [eq,den_eq] at e
  have u : (p:ℝ)*L - P*V ≤ c*b.scaleX := by
    apply le_of_mul_le_mul_left _ (mul_pos hw hd)
    linarith only [e]
  unfold Line rateOf
  rw [←mul_div_assoc,←sub_div,div_le_div_iff₀ hs P_pos]
  rw [sub_mul,mul_right_comm (p/P:ℝ),div_mul_cancel₀ _ P_pos.ne']
  linarith only [u]

theorem forms_line (h : b.support d q y p c = true)
    (hq : Realizes b.len q (fun i => b.quantity*Q i))
    (hy : Realizes b.len y (fun i => 6*d.width/(T:ℝ)*Y i))
    (hs : 0 < b.scaleX) (hd : 0 < b.quantity) (hw : 0 < d.width)
    (hi : i < b.len) : Line (Q i/b.scaleX) (Y i/b.scaleX) p c := by
  have e := (hq.scale (d.width*p)).compare
    ((hy.scale (P*T*S*S*b.denom)).add (lit_ok b.len (d.width*b.den*c))) h hi
  simp only [Nat.cast_mul] at e
  exact normalized hs hd (Nat.cast_pos.mpr hw) e

theorem accept_forms (h : b.validAt d q y prices largest = true)
    (hq : Realizes b.len q (fun i => b.quantity*Q i))
    (hy : Realizes b.len y (fun i => 6*d.width/(T:ℝ)*Y i))
    (hs : 0 < b.scaleX) (hd : 0 < b.quantity) (hw : 0 < d.width)
    (hi : i < b.len) : Accept (Q i/b.scaleX) (Y i/b.scaleX) prices := by
  simp only [validAt,Bool.and_eq_true,List.all_eq_true] at h
  constructor
  · have e := (hq.scale P).compare (lit_ok b.len (b.den*largest)) h.1 hi
    rw [Nat.cast_mul,den_eq] at e
    rw [rateOf,div_le_div_iff₀ hs P_pos]
    apply le_of_mul_le_mul_left _ hd
    linarith only [e]
  intro p c hc
  exact forms_line (h.2 (p,c) hc) hq hy hs hd hw hi

theorem unscale {q y w lam : ℝ} (hs : 0 < b.scaleX)
    (h : lam*(q/b.scaleX)-w ≤ y/b.scaleX) : lam*q ≤ y+b.scaleX*w := by
  rw [← mul_div_assoc,sub_le_iff_le_add,add_comm,div_le_iff₀ hs] at h
  rw [add_mul,div_mul_cancel₀ _ hs.ne'] at h
  linarith only [h]

end Band
end
end Prophet58.Channel
