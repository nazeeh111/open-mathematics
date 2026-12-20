import Prophet58.ChannelValues
import Prophet58.ChannelClock

/-! Correct the time derivative by an increasing scalar. The
scaled differences used at a junction may have distinct widths. -/
namespace Prophet58.Channel
noncomputable section
open Set Form
set_option maxHeartbeats 1400000

def chord (a b t : ℝ) := (1-t)*a+t*b

theorem chord_sub (a b c d t : ℝ) :
    chord a b t-chord c d t = chord (a-c) (b-d) t := by unfold chord; ring

theorem chord_mono {a b t s : ℝ} (h : a ≤ b) (u : t ≤ s) :
    chord a b t ≤ chord a b s := by
  unfold chord
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u)]

theorem chord_anti {a b t s : ℝ} (h : b ≤ a) (u : t ≤ s) :
    chord a b s ≤ chord a b t := by
  unfold chord
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u)]

theorem chord_zero (a b : ℝ) : chord a b 0 = a := by simp [chord]
theorem chord_one (a b : ℝ) : chord a b 1 = b := by simp [chord]

theorem quad_diff {a b c r X Y : ℝ} (h : (Y-X)*r=2) (s t : ℝ) :
    (chord X Y s-chord X Y t)*
      (chord (r*(b-a)) (r*(c-b)) s + chord (r*(b-a)) (r*(c-b)) t) =
       2*(quad a b c s - quad a b c t) := by
  calc
    _ = (Y-X)*r*(quad a b c s - quad a b c t) := by unfold chord quad;ring
    _ = _ := by rw [h]

theorem quad_rise {a b c r X Y s t A B : ℝ} (x : X ≤ Y)
    (h : (Y-X)*r=2) (e : t ≤ s) (l : A ≤ B)
    (m : r*(c-b)-B ≤ r*(b-a)-A) :
    (chord X Y s-chord X Y t)*chord (r*(b-a)) (r*(c-b)) s + quad a b c t -
      (chord X Y s-chord X Y t)*(chord A B s-chord A B t) ≤ quad a b c s := by
  have p := sub_nonneg.mpr (chord_mono x e)
  have q := chord_anti m e
  rw [← chord_sub,← chord_sub] at q
  linarith only [quad_diff (a:=a) (b:=b) (c:=c) h s t,
    mul_le_mul_of_nonneg_left q p, mul_nonneg p (sub_nonneg.mpr (chord_mono l e))]

namespace Band
def raiseBy (b : Band) (r : ℕ) : ℝ := b.scaleX*((r:ℝ)/S)

def velocity (b : Band) (n a c : ℕ) (i : ℤ) :=
  2*(T:ℝ)/n * (b.profile c i-b.profile a i)

def driftAt (b : Band) (n z a c : ℕ) (i : ℤ) :=
  b.velocity n a c i - b.raiseBy z

variable {b : Band} {n z a c : ℕ}

theorem drift_core (b : Band) (n z a c : ℕ) (i : ℤ) :
    b.driftAt n z a c (b.core i) = b.driftAt n z a c i := by
  simp only [driftAt,velocity,← b.difference c a i]

theorem gradient_ok (ha : b.shape a = true) (hc : b.shape c = true) (hn : 0 < n) (z : ℕ) :
    Realizes b.len (b.gradient n z a c)
      (fun i => (n:ℝ)*S*b.driftAt n z a c i) := by
  apply ((((middle_ok hc).sub (middle_ok ha)).scale (2*T*S)).sub
    (lit_ok b.len (b.R*U*n*z))).transform
  intro i _
  simp only [Nat.cast_mul,Nat.cast_ofNat,driftAt,velocity,raiseBy,scaleX]
  have p : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have q := S_pos
  field_simp
  ring

theorem compare_grads {y a' c' : ℕ}
    (ha : b.shape a = true) (hc : b.shape c = true)
    (ha' : b.shape a' = true) (hc' : b.shape c' = true) (hn : 0 < n)
    (h : le b.len (b.gradient n z a c) (b.gradient n y a' c') = true) (i : ℤ) :
    b.driftAt n z a c i ≤ b.driftAt n y a' c' i := by
  have p := (gradient_ok ha hc hn z).compare (gradient_ok ha' hc' hn y) h
    ((b.core_le i).trans_lt b.len_last)
  rw [drift_core,drift_core] at p
  exact le_of_mul_le_mul_left p (mul_pos (Nat.cast_pos.mpr hn) S_pos)

theorem cross_grads {y a' c' m : ℕ}
    (ha : b.shape a = true) (hc : b.shape c = true)
    (ha' : b.shape a' = true) (hc' : b.shape c' = true) (hn : 0 < n) (hm : 0 < m)
    (h : le b.len (times m (b.gradient n z a c))
      (times n (b.gradient m y a' c')) = true) (i : ℤ) :
    b.driftAt n z a c i ≤ b.driftAt m y a' c' i := by
  have p := ((gradient_ok ha hc hn z).scale m).compare ((gradient_ok ha' hc' hm y).scale n)
    h ((b.core_le i).trans_lt b.len_last)
  rw [drift_core,drift_core] at p
  have hp : (0:ℝ) < m*(n*(S:ℝ)) := mul_pos (Nat.cast_pos.mpr hm)
    (mul_pos (Nat.cast_pos.mpr hn) S_pos)
  apply le_of_mul_le_mul_left _ hp
  linarith only [p]

theorem raise_mono {u v : ℕ} (b : Band) (h : u ≤ v) :
    b.raiseBy u ≤ b.raiseBy v :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) S_pos.le)
    (by unfold scaleX;positivity)

end Band
end
end Prophet58.Channel
