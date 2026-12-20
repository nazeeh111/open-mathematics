import Prophet58.ChannelInterpolate
import Prophet58.ChannelValues

/-! The cubic Bernstein weights mix a quadratic in time with the
linear interpolation of the two displacements. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 1600000

theorem cubic {a b c e f g d h p w v t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1)
    (h₀ : w*tri 0 a e ≤ v*tri 0 d h + p)
    (h₁ : w*tri 1 b e ≤ v*tri 1 d h + p)
    (h₂ : w*tri 2 c f ≤ v*tri 2 d h + p)
    (h₃ : w*tri 3 c g ≤ v*tri 3 d h + p) :
    w*((1-t)*quad a b c t + t*quad e f g t) ≤ v*((1-t)*d+t*h)+p := by
  have pos := ht.1
  have neg := sub_nonneg.mpr ht.2
  have r := mul_le_mul_of_nonneg_left h₀ (pow_nonneg neg 3)
  have s := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3*t*(1-t)^2 by positivity)
  have u := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3*t^2*(1-t) by positivity)
  have z := mul_le_mul_of_nonneg_left h₃ (pow_nonneg pos 3)
  simp only [tri, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at r s u z
  unfold quad
  linarith only [r,s,u,z]

namespace Band
variable {m : Meta} {s : Slab} {e : Bound} {i : ℕ} {x w t z : ℝ}

theorem Base.bent {b : Band} (h : b.Base s) (ht : t ∈ Icc (0:ℝ) 1) :
    Bent (b.atTime s t) :=
  bezier_bent (convex h.1) (convex h.2.1) (convex h.2.2.1) ht

theorem Base.lower {b : Band} (h : b.Base s) (ht : t ∈ Icc (0:ℝ) 1)
    (x : ℝ) : 0 ≤ heightAt (b.atTime s t) x ∧
       (x-b.J-1/2)*U ≤ heightAt (b.atTime s t) x := by
  rw [atTime,bezier_H]
  exact ⟨quad_const_le ht (pos_height h.1 x) (pos_height h.2.1 x)
      (pos_height h.2.2.1 x),
    quad_const_le ht (linear_height h.1 x) (linear_height h.2.1 x)
      (linear_height h.2.2.1 x)⟩

theorem Base.speed {b : Band} (h : b.Base s) (ht : t ∈ Icc (0:ℝ) 1)
    (x : ℝ) : 0 ≤ heightAt (b.speedTime s t) x :=
  dash_pos (fun _ => h.order) (by positivity) ht x

theorem time_step {b : Band} (ht : t ∈ Icc (0:ℝ) 1)
    {p : ℝ} (q : ∀ j ≤ 3, w*b.localQ s e j x ≤ b.localD s j x + p) :
    w*(b.ratio*e.k)*((1-t)*remainder (b.atTime s t) x (shift e.left) +
      t*remainder (b.atTime s t) x (shift e.right)) ≤ heightAt (b.speedTime s t) x + p := by
  rw [atTime,bezier_Q,bezier_Q,speedTime,dash_H]
  have r := q 0 (by decide)
  have u := q 1 (by decide)
  have v := q 2 (by decide)
  have a := q 3 (by decide)
  simp only [localQ,localD,← mul_assoc w] at r u v a
  rw [← mul_assoc w]
  exact cubic ht r u v a

theorem inner_step (a : slopeTest m.j m.mu m.rates = true)
    (hx : 0 < m.zone.scaleX) (hd : 0 < (m.zone.denom:ℝ))
    (h : m.zone.Base s) (f : m.zone.Limits e)
    (ok : m.zone.panel s e (lines m.rates) largest = true)
    (hi : i+1 < m.zone.len) (hp : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (gz : z ≤ (1-t)*shift e.left+t*shift e.right) (hw : 0 ≤ w) :
    w*(m.zone.ratio*e.k)*remainder (m.zone.atTime s t) (i+x) z ≤
       heightAt (m.zone.speedTime s t) (i+x) + power m w := by
  have r := h.bent ht
  have g : remainder (m.zone.atTime s t) (i+x) z ≤
      (1-t)*remainder (m.zone.atTime s t) (i+x) (shift e.left) +
        t*remainder (m.zone.atTime s t) (i+x) (shift e.right) :=
    (sub_le_sub_right (r.mono (x:=i+x) hz gz) _).trans
       (r.defect_chord (i+x) (shift e.left) (shift e.right) ht)
  have l : 0 ≤ w*(m.zone.ratio*e.k) := by unfold ratio; positivity
  exact (mul_le_mul_of_nonneg_left g l).trans
    (time_step ht (fun _ hj => spatial a hx hd h f ok hj hi hp hw))

end Band
end
end Prophet58.Channel
