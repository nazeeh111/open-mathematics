import Prophet58.StripSpace

/-! Interpolation in time. A backward step of length at most one
meets at most two affine pieces. The proportions in the two time
interpolations need not be equal. -/
namespace Prophet58.Strip
noncomputable section
open Pair

variable {p d x y a b : ℝ}

theorem triangle (hp : 0 ≤ p) (hl : p ≤ d) (hd : 0 < d) (hu : d ≤ 1)
    (h₁ : a ≤ d*x) (h₂ : a ≤ d*y) (h₃ : b ≤ d*y) :
    mix p b a ≤ (d-p)*x+p*y := by
  have s := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hl)
  have t := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp (sub_nonneg.mpr hu))
  have u := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hp hd.le)
  apply le_of_mul_le_mul_left _ hd
  unfold mix
  linarith only [s,t,u]

theorem advance {u q : ℕ → ℝ} (hd : 0 < d) (hu : d ≤ 1) (hx : d ≤ x)
    (h : ∀ i : ℕ, (i:ℝ) ≤ x → q i ≤ d*diff u i ∧ q (i+1) ≤ d*diff u i) :
    interp q x ≤ interp u x-interp u (x-d) := by
  let i := ⌊x⌋₊
  have h₀ := hd.le.trans hx
  have hb : (i:ℝ) ≤ x := Nat.floor_le h₀
  have he : x < (i:ℝ)+1 := Nat.lt_floor_add_one x
  have hp := frac_nn h₀
  have hy := sub_nonneg.mpr hx
  rw [knot q x]
  change mix (frac x) (q (i+1)) (q i) ≤ _
  obtain ⟨f,g⟩ := h i hb
  have e : frac x=x-i := rfl
  rcases le_or_gt d (frac x) with s|s
  · have k := mix_mono hp (frac_le x) g f
    have m : ⌊x-d⌋₊ = i := (Nat.floor_eq_iff hy).mpr
      ⟨by linarith only [s,e],by linarith only [he,hd]⟩
    refine k.trans_eq ?_
    unfold mix diff
    simp only [interp,m,show ⌊x⌋₊=i from rfl]
    ring
  have n : 0 < i := Nat.pos_of_ne_zero (by
    intro z
    rw [z,Nat.cast_zero,sub_zero] at e
    linarith only [e,s,hx])
  obtain ⟨j,hj⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  have h₁ : (i:ℝ) = (j:ℝ)+1 := by rw [hj,Nat.cast_succ]
  have m : ⌊x-d⌋₊ = j := (Nat.floor_eq_iff hy).mpr
    ⟨by linarith only [hb,h₁,hu],by linarith only [h₁,s,e]⟩
  have k := (h j (by linarith only [h₁,hb])).2
  rw [← hj] at k
  refine (triangle hp s.le hd hu k f g).trans_eq ?_
  simp only [interp,m,show ⌊x⌋₊=i from rfl,e,diff,hj,Nat.cast_succ]
  ring

theorem temporal {u q : ℕ → ℝ} {c : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hx : d ≤ x)
    (h : ∀ i : ℕ, (i:ℝ) ≤ x →
      p*q i ≤ (1-p)*d*diff u i+c ∧ p*q (i+1) ≤ (1-p)*d*diff u i+c) :
    p*interp q x ≤ (1-p)*(interp u x-interp u (x-d))+c := by
  have a := advance (q := fun i => p*q i-c) (u := fun i => (1-p)*u i) hd hu hx
    (fun i hi => by
      obtain ⟨b,e⟩ := h i hi
      simp only [diff] at b e ⊢
      constructor <;> linarith only [b,e])
  simp only [interp] at a ⊢
  linarith only [a]

def evalTime (u : ℕ → ℕ → ℝ) (x : ℝ) := fun i => interp (fun t => u t i) x

theorem conv_time {u : ℕ → ℕ → ℝ} (hx : 0 ≤ x)
    (h : convex (u ⌊x⌋₊)) (h' : convex (u (⌊x⌋₊+1))) :
    convex (evalTime u x) := by
  have r : evalTime u x = fun i => mix (frac x) (u (⌊x⌋₊+1) i) (u ⌊x⌋₊ i) := by
    ext i
    apply knot
  rw [r]
  exact blend_convex h' h (frac_nn hx) (frac_le x)

theorem form_time (a u : ℕ → ℕ → ℝ) (i : ℕ) (g x : ℝ) :
    form (evalTime a x) (evalTime u x) i g =
      interp (fun r => form (a r) (u r) i g) x := by
  simp only [form,evalTime,interp,diff]
  ring

end
end Prophet58.Strip
