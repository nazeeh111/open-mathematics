import Prophet58.ChannelOrdinates
import Prophet58.ChannelOutside
import Prophet58.ChannelPrices
import Prophet58.ChannelTable

/-! The four time coefficients combine two neighboring rows.
The two choices of the middle space coefficient are independent. -/
namespace Prophet58.Channel
noncomputable section
open Form
set_option maxHeartbeats 1400000

def tri (j : ℕ) (a b : ℝ) := ((3-(j:ℝ))*a+j*b)/3
def power (m : Meta) (lam : ℝ) := m.zone.scaleX*(weight m.mu * lam^(m.j+1))

namespace Band

def Base (b : Band) (s : Slab) :=
  b.shape s.a = true ∧ b.shape s.b = true ∧ b.shape s.c = true ∧
  b.len ≥ 1 ∧ 0 < s.width ∧
  le b.len (b.col s.a b.offset) (b.col s.b b.offset) = true ∧
  le b.len (b.col s.b b.offset) (b.col s.c b.offset) = true

def Limits (b : Band) (e : Bound) :=
  e.left/S+2 ≤ b.offset ∧ e.right/S+2 ≤ b.offset

def cellD (b : Band) (d : Slab) (j : ℕ) (mid : Bool) (i : ℕ) : ℝ :=
  let f := fun x => controlAt (b.profile x) i mid
  2*(T:ℝ)/d.width * tri j (f d.b - f d.a) (f d.c - f d.b)

def cellQ (b : Band) (d : Slab) (e : Bound) (j : ℕ) (mid l r : Bool) (i : ℕ) : ℝ :=
  b.ratio*e.k * tri j (b.valueQ (lowerRow d j) e.left mid l i)
    (b.valueQ (upperRow d j) e.right mid r i)

variable {b : Band} {s : Slab} {e : Bound} {j i : ℕ} {mid l r : Bool}

theorem Base.order (h : b.Base s) {i : ℤ} :
    b.profile s.a i ≤ b.profile s.b i ∧ b.profile s.b i ≤ b.profile s.c i := by
  have lt : b.core i < b.len := (b.core_le i).trans_lt b.len_last
  have p := (middle_ok h.1).compare (middle_ok h.2.1) h.2.2.2.2.2.1 lt
  have q := (middle_ok h.2.1).compare (middle_ok h.2.2.1) h.2.2.2.2.2.2 lt
  apply And.intro
  · rw [←sub_nonneg, b.difference _ _ i]
    exact sub_nonneg.mpr p
  · rw [←sub_nonneg, b.difference _ _ i]
    exact sub_nonneg.mpr q

theorem cellD_pos (h : b.Base s) (hj : j ≤ 3) :
    0 ≤ b.cellD s j mid i := by
  have a : 0 ≤ (3:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hj)
  unfold cellD tri
  refine mul_nonneg (by positivity) (div_nonneg (add_nonneg
    (mul_nonneg a (sub_nonneg.mpr ?_)) (mul_nonneg (by positivity) (sub_nonneg.mpr ?_)))
      (by norm_num))
  · cases mid
    · exact div_le_div_of_nonneg_right (add_le_add h.order.1 h.order.1) (by norm_num)
    · exact h.order.1
  · cases mid
    · exact div_le_div_of_nonneg_right (add_le_add h.order.2 h.order.2) (by norm_num)
    · exact h.order.2

theorem drift_ok (h : b.Base s) (hj : j ≤ 3) (mid : Bool) :
    Realizes b.len (b.drift s j mid)
      (fun i => 6*s.width/(T:ℝ)*b.cellD s j mid i) := by
  have a := control_ok h.1 mid
  have c := control_ok h.2.1 mid
  have d := control_ok h.2.2.1 mid
  refine ((((c.sub a).scale (3-j)).add ((d.sub c).scale j)).scale 2).transform ?_
  intro i _
  have t : 0 < (T:ℝ) := T_pos
  have w : 0 < (s.width:ℝ) := Nat.cast_pos.mpr h.2.2.2.2.1
  simp only [cellD,tri,Nat.cast_sub hj,Nat.cast_ofNat]
  rw [← mul_assoc (6*(s.width:ℝ)/T),show 6*(s.width:ℝ)/T*(2*T/s.width)=12 by field_simp;ring]
  ring

theorem need_ok (hp : 0 < (b.denom:ℝ)) (h : b.Base s) (f : b.Limits e)
    (hj : j ≤ 3) (l₀ : mid=false → l=false) (r₀ : mid=false → r=false) :
    Realizes b.len (b.need s e j mid l r)
      (fun i => b.quantity*b.cellQ s e j mid l r i) := by
  have left : b.shape (lowerRow s j) = true := by
    unfold lowerRow
    split
    · exact h.1
    split
    · exact h.2.1
    · exact h.2.2.1
  have right : b.shape (upperRow s j) = true := by
    unfold upperRow
    split
    · exact h.1
    split
    · exact h.2.1
    · exact h.2.2.1
  have a := excess_ok left f.1 mid l l₀
  have c := excess_ok right f.2 mid r r₀
  refine (((a.scale (3-j)).add (c.scale j)).scale (b.numer*e.k)).transform ?_
  intro i _
  simp only [cellQ,tri,quantity,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_ofNat]
  have t : (b.numer:ℝ) = b.ratio*b.denom := (div_mul_cancel₀ _ hp.ne').symm
  rw [t]
  ring

theorem panel_edge {ps : Prices} (ok : b.panel s e ps largest = true)
    (hj : j ≤ 3) (mid l r : Bool)
    (l₀ : mid=false → l=false) (r₀ : mid=false → r=false) :
    b.vertex s e ps largest j mid l r = true := by
  simp only [panel,Bool.and_eq_true] at ok
  have w : b.edge s e ps largest j = true := by
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with h|h|h|h <;> subst j
    · exact ok.1.1.1
    · exact ok.1.1.2
    · exact ok.1.2
    · exact ok.2
  simp only [edge,Bool.and_eq_true] at w
  cases mid
  · rw [l₀ rfl,r₀ rfl]
    exact w.1.1.1.1
  cases l <;> cases r
  · exact w.1.1.1.2
  · exact w.1.2
  · exact w.1.1.2
  · exact w.2

theorem vertex_bound {m : Meta}
    (a : slopeTest m.j m.mu m.rates = true)
    (hx : 0 < m.zone.scaleX) (hd : 0 < (m.zone.denom:ℝ))
    (h : m.zone.Base s) (f : m.zone.Limits e)
    (ok : m.zone.panel s e (lines m.rates) largest = true)
    (hj : j ≤ 3) (hi : i < m.zone.len)
    (l₀ : mid=false → l=false) (r₀ : mid=false → r=false)
    {w : ℝ} (hw : 0 ≤ w) :
    w*m.zone.cellQ s e j mid l r i ≤ m.zone.cellD s j mid i + power m w := by
  have z := panel_edge ok hj mid l r l₀ r₀
  unfold vertex at z
  have t := accept_forms (Q:=m.zone.cellQ s e j mid l r) (Y:=m.zone.cellD s j mid)
    (d:=s) z (need_ok hd h f hj l₀ r₀)
    (drift_ok h hj mid) hx (quantity_pos hd) h.2.2.2.2.1 hi
  exact unscale hx (prices_sound a t
    (div_nonneg (cellD_pos h hj) hx.le) hw)

end Band
end
end Prophet58.Channel
