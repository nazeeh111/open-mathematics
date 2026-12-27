import Lag.Convex
import Prophet58.PolarSlope

/-! A chord estimate that is uniform in the action at the state. -/
namespace Prophet58.Lag
noncomputable section
open Coin
set_option maxHeartbeats 1100000

theorem chord {F : ℝ → ℝ} {s x y t u d : ℝ}
    (hx : F u + (x-u)*d ≤ F x) (hy : F u+(y-u)*d ≤ F y)
    (a : x ≤ u) (c : u ≤ mix t x y) (h : F x+(y-x)*s ≤ F y)
    (l : 0 ≤ t) (r : t ≤ 1) :
    F u - u*s ≤ mix t (F x-x*s) (F y-y*s) := by
  rcases le_total s d with e|e
  · have f := mix_mono l r hx hy
    have k := mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr e)
    unfold mix at *
    linarith only [f,k]
  · have f := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr e)
    have k := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr r)
    unfold mix
    linarith only [f,k,hx]

namespace Mesh
variable {m : ℕ} (G : Mesh m) {i b : ℕ} {w t : ℝ}

def leftgap (b i : ℕ) (w : ℝ) := G.price (b+1) w-G.line (b+1) (i+1) w
def rightgap (b i : ℕ) (z : ℝ) := G.price b z-G.line (b+1) (i+1) (1+z)

theorem end_zero (b i : ℕ) : G.rightgap b i (G.z (i+1)) = 0 := by
  have k := G.derived b (i+1)
  rw [G.gap] at k
  unfold rightgap line
  linarith only [k]

theorem start_zero (b i : ℕ) :
    mix (1-G.q) (G.leftgap b i (G.x i)) (G.rightgap b i (G.z i)) = 0 := by
  have e : G.price (b+1) (G.x (i+1)) = (1-G.q)*G.price (b+1) (G.x i)+
      G.q*G.price b (G.z i) := by
    unfold price
    rw [G.end_point,recursion]
  have a := G.move i
  rw [G.gap] at a
  have f := congrArg (fun u => u*G.slope (b+1) (i+1)) a
  dsimp only at f
  unfold mix leftgap rightgap line
  linarith only [e,f]

theorem from_left (b : ℕ) (a : G.x i ≤ w) (c : w ≤ G.x (i+1))
    (e : w = mix t (G.x i) (G.x (i+1))) :
    G.leftgap b i w = t*G.leftgap b i (G.x i) := by
  have f := G.ends (b+1) i
  unfold leftgap
  rw [G.segment _ a c]
  unfold line
  rw [e,f]
  unfold mix
  ring

theorem from_right (b : ℕ) (a : G.x i ≤ w) (c : w ≤ G.x (i+1))
    (l : 0 ≤ t) (r : t ≤ 1) (e : w = mix t (G.x i) (G.x (i+1))) :
    G.rightgap b i (feedback m w) ≤ t*G.rightgap b i (G.z i) := by
  have hw := (G.range i).1.trans a
  have hu := c.trans_lt (G.range (i+1)).2
  have u := (feedback_range hw hu.le).1
  have v : feedback m w ≤ G.x (i+1) :=
    ((feedback_order hw c (G.range (i+1)).2.le).1.trans (G.back (i+1)).2)
  have A := fun j => ((G.back j).2.trans_lt (G.range j).2)
  obtain ⟨s,f⟩ := G.tangent b (G.ordered_price b).1 u (v.trans_lt (G.range _).2)
  have h : feedback m w ≤ mix t (G.z i) (G.z (i+1)) := by
    obtain ⟨d,hd,g⟩ := Polar.contact m hw hu.le
    have p := mix_mono l r (Polar.tangent m (G.range i).1 (G.range i).2.le hd.1)
      (Polar.tangent m (G.range (i+1)).1 (G.range (i+1)).2.le hd.1)
    rw [g,e]
    apply le_trans _ p
    unfold mix
    exact le_of_eq (by ring)
  have k := chord (x:=G.z i) (y:=G.z (i+1)) (f _ (G.back i).1 (A i)) (f _ (G.back (i+1)).1 (A (i+1)))
    (feedback_order (G.range i).1 a hu.le).1 h
    (G.across ((G.ordered_price b).2 i)) l r
  have z := G.end_zero b i
  have d := congrArg (fun y : ℝ => (1-t)*y) z
  dsimp only at d
  unfold mix at k
  unfold rightgap line at d ⊢
  linarith only [k,d]

end Mesh
end
end Prophet58.Lag
