import Comparison.Rail

namespace Prophet58.Support.Delay
open Set Channel Channel.Form Curve
structure SliceData where
  n : ℕ
  mid : ℕ
  last : ℕ
  low : Rate
  high : Rate
  right : Rate

namespace SliceData

def admissible (z : SliceData) (b : Band) (v : ℕ) (prev : Rate) : Bool :=
  let n := z.n
  let X := times 2 (column b z.mid-column b v)
  let Y := times 2 (column b z.last-column b z.mid)
  let L := z.low.row b
  let R := z.high.row b
  let P := prev.row b
  let T := z.right.row b
  let ok := le b.len
  decide (0 < n) && ok L P && ok (times n L) X &&
    ok (times n R) Y &&
    ok (times (2*n*n) R) (X + times (2*n-1) Y) &&
    ok (times (2*n) (times (n-1) L + R)) (times (2*n-1) X + Y) &&
    ok (times (2*n-1) L + R) (times n P + X) &&
    ok (times n T) Y &&
    ok (times (2*n*n) T) (X + times (2*n-1) Y)

noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 4300000

variable {z : SliceData} {b : Band} {v : ℕ} {prev : Rate} {x : ℝ}

structure Covers (n P X Y L R T : ℝ) : Prop where
  pos : 1 ≤ n
  floor : Floor (1/n) (n*P) X Y (n*L) (n*R)
  endLow : n*T ≤ Y
  endHigh : n*T ≤ avg (1-1/n/2) X Y

theorem line {n P X Y L R T : ℝ} (hn : 1 ≤ n)
    (p : L ≤ P) (l : n*L ≤ X) (r : n*R ≤ Y)
    (last : 2*n*n*R ≤ X + (2*n-1)*Y)
    (early : 2*n*((n-1)*L+R) ≤ (2*n-1)*X + Y)
    (joint : (2*n-1)*L+R ≤ n*P+X)
    (a : n*T ≤ Y) (c : 2*n*n*T ≤ X + (2*n-1)*Y) :
    Covers n P X Y L R T := by
  have h : 0 < n := by linarith only [hn]
  refine ⟨hn,⟨by positivity,(div_le_one h).mpr hn,mul_le_mul_of_nonneg_left p h.le,
    l,r,?_,?_,?_⟩,a,?_⟩
  · unfold avg
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [last]
  · unfold avg
    field_simp
    rw [div_le_div_iff₀ h (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left early h.le]
  · unfold avg
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith only [joint,mul_le_mul_of_nonneg_left joint h.le]
  unfold avg
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [c]

theorem unpack (h : z.admissible b v prev = true) (x : ℝ) :
    Covers z.n (prev.value b x) (2*(H b z.mid x-H b v x)) (2*(H b z.last x-H b z.mid x))
      (z.low.value b x) (z.high.value b x) (z.right.value b x) := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨n,p⟩,l⟩,r⟩,e⟩,a⟩,u⟩,k⟩,y⟩ := h
  have X := (difference_ok (b:=b) z.mid v).scale 2
  have Y := (difference_ok (b:=b) z.last z.mid).scale 2
  have L := rate_ok z.low b
  have R := rate_ok z.high b
  have T := rate_ok z.right b
  have P := rate_ok prev b
  have h₁ := L.compare P p x
  have h₂ := (L.scale z.n).compare X l x
  have h₃ := (R.scale z.n).compare Y r x
  have h₄ := (R.scale (2*z.n*z.n)).compare (X.combine (Y.scale (2*z.n-1))) e x
  have h₅ := (((L.scale (z.n-1)).combine R).scale (2*z.n)).compare
    ((X.scale (2*z.n-1)).combine Y) a x
  have h₆ := ((L.scale (2*z.n-1)).combine R).compare ((P.scale z.n).combine X) u x
  have h₇ := (T.scale z.n).compare Y k x
  have h₈ := (T.scale (2*z.n*z.n)).compare (X.combine (Y.scale (2*z.n-1))) y x
  simp only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_sub (show 1 ≤ 2*z.n by omega),
    Nat.cast_sub (show 1 ≤ z.n by omega),Nat.cast_mul] at h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact line (by exact_mod_cast n) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

end
end SliceData
end Prophet58.Support.Delay
