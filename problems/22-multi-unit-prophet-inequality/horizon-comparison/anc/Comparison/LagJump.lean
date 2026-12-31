import Prophet58.ChannelClock
import Comparison.InvoiceTime

/-! The time grid can be much coarser than the horizon. A rational
test on the logarithm, followed by a chord, bounds the actual jump. -/
namespace Prophet58.Support.Delay
open Set Real Channel
structure Gate where
  logDen : ℕ
  jump : ℕ

def Gate.check (g : Gate) (B C i H c : ℕ) (p : Shift) : Bool :=
  let w := i*S-C
  decide (g.logDen < 256*S ∧
    w*(256*S+g.logDen)^128 ≤ (B*S)*(256*S-g.logDen)^128 ∧
    B*S*S ≤ B*S*g.jump + w*(S+g.logDen) ∧
    H*g.jump+p.l*S*S ≤ c*S*S + S*p.r)

def waitOK (a : Angle) (h C : ℕ) : Bool :=
  decide (2*h*S+(2*a.band.J+1)*S*S ≤ 2*h*C)

noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 4800

variable {B C i j c H m u : ℕ} {g g' : Gate} {p p' : Shift} {a : Angle}
  {t w X : ℝ}

theorem Gate.dominates (h : g.check B C i H c p = true) :
    H/(S:ℝ)*(g.jump/(S:ℝ)) ≤ p.val c := by
  simp only [check,decide_eq_true_eq] at h
  have e := (Nat.cast_le (α:=ℝ)).mpr h.2.2.2
  simp only [Nat.cast_add,Nat.cast_mul] at e
  unfold Shift.val
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos S_pos S_pos),add_mul,
    ← mul_assoc ((p.r:ℝ)/S),div_mul_cancel₀ _ S_pos.ne']
  linarith only [e]

theorem Gate.line (h : g.check B C i H c p = true)
    (bp : 0 < B) (hx : 0 < X) :
    1-X+((i*S-C:ℕ):ℝ)/((B:ℝ)*S)*log X ≤ g.jump/(S:ℝ) := by
  simp only [check,decide_eq_true_eq] at h
  obtain ⟨loglt,logh,base,_⟩ := h
  let r : ℝ := ((i*S-C:ℕ):ℝ)/((B:ℝ)*S)
  have sp := S_pos
  have v := (Nat.cast_le (α:=ℝ)).mpr base
  simp only [Nat.cast_mul,Nat.cast_add] at v
  have k : 1-r*(1+(g.logDen:ℝ)/S) ≤ (g.jump:ℝ)/S := by
    apply le_of_mul_le_mul_left _ (show 0 < (B:ℝ)*S*S by positivity)
    rw [mul_sub,mul_one,show B*S*S*(g.jump/(S:ℝ))=B*S*(g.jump:ℝ) by field_simp;ring,
      show (B:ℝ)*S*S*(r*(1+(g.logDen:ℝ)/S))=((i*S-C:ℕ):ℝ)*(S+g.logDen) by
        unfold r;field_simp]
    linarith only [v]
  have r0 : 0 ≤ r := by unfold r; positivity
  change 1-X+r*log X ≤ _
  rcases r0.eq_or_lt with a|a
  · rw [← a] at k ⊢
    linarith only [k,hx]
  have small : (g.logDen:ℝ)/S < 256 := (div_lt_iff₀ sp).mpr (by exact_mod_cast loglt)
  have logbound : log r ≤ -((g.logDen:ℝ)/S) := by
    apply Pair.rational_log (by positivity) small a
    have j : (↑(256*S-g.logDen:ℕ):ℝ) = 256*(S:ℝ)-g.logDen := by
      rw [Nat.cast_sub loglt.le];push_cast;rfl
    have s : ((i*S-C:ℕ):ℝ)*(256*(S:ℝ)+g.logDen)^128 ≤
        ((B:ℝ)*S)*(256*(S:ℝ)-g.logDen)^128 := by
      rw [← j]
      exact_mod_cast logh
    rw [show (256:ℝ)+g.logDen/(S:ℝ)=(256*S+g.logDen:ℝ)/S by field_simp,
      show (256:ℝ)-g.logDen/(S:ℝ)=(256*S-g.logDen:ℝ)/S by field_simp,
      div_pow,div_pow,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold r
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((B:ℝ)*S)]
    exact s
  have b := log_le_sub_one_of_pos (div_pos hx a)
  rw [log_div hx.ne' a.ne'] at b
  have d := mul_le_mul_of_nonneg_right b a.le
  rw [sub_mul (X/_),div_mul_cancel₀ _ a.ne'] at d
  linarith only [k,d,mul_le_mul_of_nonneg_left logbound a.le]

theorem Gate.full (h : g.check B C i H c p = true) (bp : 0 < B)
    (z : i*S ≤ C) : 1 ≤ g.jump/(S:ℝ) := by
  have e := h
  simp only [check,decide_eq_true_eq] at e
  have f := e.2.2.1
  rw [Nat.sub_eq_zero_of_le z,zero_mul,add_zero] at f
  exact (one_le_div S_pos).mpr
    (Nat.cast_le.mpr (Nat.le_of_mul_le_mul_left f (Nat.mul_pos bp (by decide))))

theorem Gate.interpolate (r : g.check B C i H c p = true)
    (s : g'.check B C (i+j) H c p' = true)
    (seam : C < i*S ∨ S ≤ g'.jump)
    (bp : 0 < B) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : X ∈ Icc (0:ℝ) 1) (z : (i:ℝ)+j*t-C/(S:ℝ) ≤ B*X) :
    1-X+X*log X ≤ Curve.avg t (g.jump/(S:ℝ)) (g'.jump/(S:ℝ)) := by
  have d := log_nonpos hx.1 hx.2
  have v : 1-X+X*log X ≤ 1 := by linarith only [hx.1,mul_nonpos_of_nonneg_of_nonpos hx.1 d]
  by_cases q : C < i*S
  · have sp := S_pos
    have r1 : C ≤ (i+j)*S := q.le.trans (Nat.mul_le_mul_right S (by omega))
    have k : Curve.avg t (((i*S-C:ℕ):ℝ)/((B:ℝ)*S))
        ((((i+j)*S-C:ℕ):ℝ)/((B:ℝ)*S)) ≤ X := by
      rw [Nat.cast_sub q.le,Nat.cast_sub r1,Nat.cast_mul,Nat.cast_mul,Nat.cast_add]
      unfold Curve.avg
      rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity)]
      have u := mul_le_mul_of_nonneg_right z sp.le
      rw [sub_mul,div_mul_cancel₀ _ sp.ne'] at u
      linarith only [u]
    have e : 0 < X := by
      have f : (C:ℝ)/S < (i:ℝ) := (div_lt_iff₀ sp).mpr (by exact_mod_cast q)
      have d0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) ht.1
      by_contra! bad
      linarith only [f,d0,z,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg B) bad]
    have a0 := mul_le_mul_of_nonneg_left (Gate.line r bp e) (sub_nonneg.mpr ht.2)
    have a1 := mul_le_mul_of_nonneg_left (Gate.line s bp e) ht.1
    have c0 := mul_le_mul_of_nonpos_right k d
    unfold Curve.avg at c0 ⊢
    linarith only [a0,a1,c0]
  have a0 := Gate.full r bp (le_of_not_gt q)
  have a1 := (one_le_div S_pos).mpr (Nat.cast_le.mpr (seam.resolve_left q))
  unfold Curve.avg
  linarith only [v,mul_le_mul_of_nonneg_left a0 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left a1 ht.1]

end
end Prophet58.Support.Delay
