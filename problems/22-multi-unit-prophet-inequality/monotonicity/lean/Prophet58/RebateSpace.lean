import Prophet58.StripLine

/-! The discretized spatial variable is 16 times the excess of the
outstanding mass over the rejection budget plus the number of selections
already made. A selection changes it by 16 minus the jump, measured from
the rejection successor. -/
namespace Prophet58.Rebate
noncomputable section
open Pair (interp)
open Strip (convex diff frac frac_nn frac_le chord through knot interp_at interp_shift weighted)

def form (a u : ℕ → ℝ) (i : ℕ) (g : ℝ) :=
  interp a (i+(16-g)) - u i + g * diff u i

variable {a u v : ℕ → ℝ} {x y p g q f : ℝ}

theorem short_jump (ca : convex a) (i : ℕ) (hg : 0 ≤ g) (hl : g ≤ q) (hu : q ≤ 16) :
    form a u i g ≤ max (form a u i 0) (form a u i q) := by
  rcases eq_or_lt_of_le (hg.trans hl) with he|hq
  · rw [show g=q by linarith]
    exact le_max_right _ _
  have m := div_nonneg hg hq.le
  have n := (div_le_one hq).mpr hl
  have e : mix (g/q) ((i:ℝ)+(16-q)) (↑(i+16:ℕ)) = i+(16-g) := by
    push_cast
    unfold mix
    field_simp
    ring
  have h := chord ca (show (0:ℝ) ≤ i+(16-q) by linarith [Nat.cast_nonneg (α := ℝ) i])
    (by positivity : (0:ℝ) ≤ ↑(i+16:ℕ)) m n
  rw [e,interp_at] at h
  have b := mix_mono m n (le_max_right (form a u i 0) (form a u i q))
    (le_max_left (form a u i 0) (form a u i q))
  have zero : form a u i 0 = a (i+16)-u i := by
    rw [form,sub_zero,zero_mul,add_zero,
      show (i:ℝ)+16=↑(i+16:ℕ) by norm_num,interp_at]
  rw [zero] at b
  unfold mix at b
  have t := congrArg (fun z => z*diff u i) (div_mul_cancel₀ g hq.ne')
  have hb := b
  rw [show (g/q)*(max (a (i+16)-u i) (form a u i q)) +
      (1-g/q)*(max (a (i+16)-u i) (form a u i q)) =
      max (a (i+16)-u i) (form a u i q) by ring] at hb
  rw [zero]
  unfold form at hb ⊢
  unfold mix at h
  linarith only [h,hb,t]

theorem cell_mix (hp : 0 ≤ p) (hg : 0 ≤ g)
    {a₀ a₁ u₀ u₁ v₀ v₁ d₀ d₁ : ℝ}
    (hd : d₀ ≤ d₁) (hx : 0 ≤ x) (hy : x ≤ 1)
    (h₀ : p*(a₀-u₀+g*d₀) ≤ (1-p)*(u₀-v₀)+f)
    (h₁ : p*(a₁-u₁+g*d₁) ≤ (1-p)*(u₁-v₁)+f) :
    mix p (mix x a₁ a₀) (mix x v₁ v₀) ≤ mix x u₁ u₀ - p*g*d₀ + f := by
  have h := mix_mono hx hy h₁ h₀
  have e := mul_le_mul_of_nonneg_left hd (show 0 ≤ x*p*g by positivity)
  unfold mix at *
  linarith only [h,e]

theorem spatial (ca : convex a) (cu : convex u) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hg : 0 ≤ g) (hb : g ≤ 16) (hx : 0 ≤ x) (hy : 0 ≤ x-p*g)
    (nodes : ∀ i : ℕ, ((i-1:ℕ):ℝ) ≤ x →
      p*form a u i g ≤ (1-p)*(u i-v i)+f) :
    mix p (interp a (x+(16-g))) (interp v x) ≤ interp u (x-p*g)+f := by
  let i := ⌊x⌋₊
  have ei : (i:ℝ) ≤ x := Nat.floor_le hx
  have eu : (↑(i-1:ℕ):ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.sub_le i 1)).trans ei
  have ev : (↑(i+1-1:ℕ):ℝ) ≤ x := by simpa using ei
  have m := cell_mix hp hg (cu (Nat.le_succ i)) (frac_nn hx) (frac_le x)
    (nodes i eu) (nodes (i+1) ev)
  have b := through cu x hy
  rw [show x-p*g-x=-(p*g) by ring,neg_mul,← sub_eq_add_neg] at b
  have a₁ : 0 ≤ (↑(i+1:ℕ):ℝ)+(16-g) :=
    add_nonneg (by positivity) (sub_nonneg.mpr hb)
  have a₂ : 0 ≤ (i:ℝ)+(16-g) :=
    add_nonneg (by positivity) (sub_nonneg.mpr hb)
  have w := chord ca a₁ a₂ (frac_nn hx) (frac_le x)
  have r : mix (frac x) ((↑(i+1:ℕ):ℝ)+(16-g)) (i+(16-g)) = x+(16-g) := by
    rw [Nat.cast_succ]
    unfold i
    unfold mix frac
    ring
  rw [r] at w
  rw [knot v x]
  refine (mix_mono hp hu w le_rfl).trans (m.trans ?_)
  rw [← show interp u x = mix (frac x) (u (i+1)) (u i) from knot u x]
  exact add_le_add b le_rfl

end
end Prophet58.Rebate
