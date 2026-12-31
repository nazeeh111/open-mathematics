import Comparison.LedgerTime
import Comparison.Route

/-! The same list of blocks works at every larger pass budget. -/
namespace Prophet58.Support.Delay
open Channel Set Segment

def walk (a : Angle) (k h c Y : ℕ) : ℕ → ℕ → Rate → List Block → Bool
  | i,u,_,[] =>
    decide (i=a.B ∧ Path.initialValue (Route.layout a) u * S ≤ 8*a.band.R*U*Y)
  | i,u,p,s::ss =>
    s.good a k h c i u p && walk a k h c Y (i+s.data.n) s.data.last s.data.right ss

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5600

variable {a : Angle} {m b i u h c k v Y : ℕ} {ss : List Block} {p : Rate}
  {F : ℝ → Curve.Level}

theorem complete (e : Setting a m h c)
    (r : Record a k m h i u v p F) (z : walk a k h c Y i v p ss = true) :
    ∃ G : ℝ → Curve.Level, goodOn G a.B ∧ charged a k m h a.B G ∧
      G 0 = Products.level a.band u ∧
      (G a.B).height a.center ≤ a.band.scaleX * (Y/(S:ℝ)) := by
  induction ss generalizing F i v p with
  | nil =>
    simp only [walk,decide_eq_true_eq] at z
    obtain ⟨eq,t⟩ := z
    subst i
    refine ⟨F,r.good,r.paid,r.initial,?_⟩
    have j := (Nat.cast_le (α:=ℝ)).mpr t
    simp only [Nat.cast_mul,Nat.cast_ofNat] at j
    rw [r.last]
    change heightAt ((Route.layout a).band.profile v) (Route.layout a).center ≤ _
    rw [Path.center_value (r:=Route.layout a) e.grid.radius,← mul_div_assoc,le_div_iff₀ S_pos]
    change _ ≤ (a.band.R:ℝ)*U*Y
    linarith only [j]
  | cons s ss ih =>
    simp only [walk,Bool.and_eq_true] at z
    exact ih (advance e r z.1) z.2

theorem real_instants (e : Setting a m h c) (hb : b ≤ m+2) :
    instant a m b ∈ Icc (0:ℝ) a.B := by
  have p := (tick_bounds e).1
  have d : (b:ℝ) ≤ m+2 := by exact_mod_cast hb
  refine ⟨mul_nonneg p.le (Nat.cast_nonneg b),?_⟩
  exact (mul_le_mul_of_nonneg_left d p.le).trans_eq (div_mul_cancel₀ _ (by positivity))

def sample (a : Angle) (m : ℕ) (F : ℝ → Curve.Level) (b : ℕ) :=
  Route.shifted a (F (instant a m (min b (m+2))))

theorem bound (e : Setting a m h c) (start : a.band.shape u = true)
    (z : walk a k h c Y 0 u p ss = true) :
    ∃ W, Bound k m a.low.deg (h/(S:ℝ)*U) (a.low.amount a.band) W ∧
      W (m+2) 0 ≤ a.band.scaleX * (Y/(S:ℝ)) := by
  obtain ⟨G,g,f,t,w⟩ := complete e (begin_record e start p k) z
  have hp := e.grid.scale
  have up := U_pos
  refine ⟨sample a m G,⟨mul_pos hp up,mul_nonneg (Band.scale_pos e.grid.space).le
    (weight_nn _),fun n x => (g _ (real_instants e (min_le_right n _))).2 _,?_,?_,?_⟩,?_⟩
  · intro x
    have r := Band.linear_height start (a.center+x/U)
    rw [show a.center+x/U-a.band.J-1/2=x/U by unfold Angle.center;ring,
      div_mul_cancel₀ _ up.ne'] at r
    simp only [sample,Nat.zero_min,tick_zero,t]
    exact r
  · intro n x
    have v := (g _ (real_instants e (min_le_right n _))).1 (a.center+x/U)
    refine ⟨(G (instant a m (min n (m+2)))).slope (a.center+x/U)/U,fun y => ?_⟩
    unfold sample Route.shifted
    convert v (a.center+y/U) using 1
    ring
  · intro n hn y yl yh
    have hn' : n+1 ≤ m+2 := hn
    obtain ⟨d,l,q⟩ := f n hn (real_instants e hn').2 y yl yh
    let x := Support.pos (h/(S:ℝ)*U) n (feedback m y)
    have r : a.center+x/U=loc a h n m y := by
      unfold x Support.pos loc
      rw [mul_right_comm (h/(S:ℝ)),mul_div_cancel_right₀ _ up.ne']
    rw [← r] at q
    simp only [sample,min_eq_left hn.le,min_eq_left hn']
    refine ⟨d*U,?_,Route.translate q⟩
    rw [mul_right_comm (h/(S:ℝ))]
    exact mul_le_mul_of_nonneg_right l up.le
  have endpoint : instant a m (m+2) = a.B := by
    unfold instant tick
    rw [Nat.cast_add,Nat.cast_ofNat,div_mul_cancel₀ _ (by positivity)]
  simpa only [sample,min_self,endpoint,Route.shifted,zero_div,add_zero] using w

end
end Prophet58.Support.Delay
