import Comparison.Settlement

/-! The reference number of choices is a unit for expressing a price.
It need not equal the selection budget of the calibrated tree.
Changing this unit leaves the price at every decision unchanged. -/
namespace Prophet58.Encounter.Wait
open Set MeasureTheory IID Channel
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 5500

variable {m k r j : ℕ} {s μ C B t : ℝ}

def inUnits (r k j : ℕ) (μ : ℝ) :=
  μ * (((k:ℝ)+1)/((r:ℝ)+1))^(j+1)

theorem price_change (r k m j : ℕ) (s μ : ℝ) :
    Support.price r m j s μ = Support.price k m j s (inUnits r k j μ) := by
  funext p
  have h : (((k:ℝ)+1)/((r:ℝ)+1))*(((m:ℝ)+2)/((k:ℝ)+1)) =
      ((m:ℝ)+2)/((r:ℝ)+1) := by field_simp;ring
  unfold Support.price Support.factor inUnits
  rw [← h, mul_pow]
  ring

theorem Line.change (L : Line r m j s μ C B t) (k : ℕ) :
    Line k m j s (inUnits r k j μ) C B t := by
  refine ⟨L.scale,L.start,L.stop,L.pos,L.cap,L.bound,?_,?_⟩
  · have h := L.nonneg
    unfold inUnits
    positivity
  intro l hl
  let q := ((k:ℝ)+1)/((r:ℝ)+1)
  have e : q*((r:ℝ)+1)=(k:ℝ)+1 := div_mul_cancel₀ _ (by positivity)
  have w := L.pay (q*l) (mul_nonneg (by unfold q;positivity) hl)
  rw [mul_right_comm q l, e, mul_comm ((k:ℝ)+1) l, mul_pow] at w
  unfold inUnits
  simpa only [q,mul_assoc] using w

namespace Integer

variable {g : Grid} {start : StartData} {h z : ℤ} {X : List Block} {ls : List Interval}

theorem change_reference (q : Budget g r m)
    (e : valid g start h z X ls = true) (k : ℕ) :
    let a := inUnits r k g.j (g.μ/g.S)
    Line k m g.j 1 a (coeff g start) (money g h z) (start.time/g.T) ∧
    reachable m (Support.price k m g.j 1 a) (money g h z) (start.time/g.T)
      (fun x => coeff g start*(start.time/g.T)*x/1) := by
  obtain ⟨f,w⟩ := prepare q e
  refine ⟨f.change k,?_⟩
  rw [← price_change]
  exact w

#print axioms change_reference
end Integer
end
end Prophet58.Encounter.Wait
