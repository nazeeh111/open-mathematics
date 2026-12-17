import Prophet58.VirtualUnits
import Prophet58.VirtualPay

/-! Uniform comparison of every level with the virtual excess count.
The possible cutoffs after exhaustion enter through exactly one second
moment. No regularity of an underlying reward law is needed. -/
namespace Prophet58.Virtual
noncomputable section
open Set Real

variable {R S A : Functional} {N k a D m u : ℝ}

def sq (a x : ℝ) := (x-a)^2

theorem included (hr : Mass R) (f : ℝ → ℝ) :
    S (fun x => (f x)^2) ≤ (R+S) (fun x => (f x)^2) :=
  le_add_of_nonneg_left (hr.nonneg _ (fun _ _ => sq_nonneg _))

theorem time_estimate (s : Units N k a D) (h : 4 ≤ D)
    (hr : Mass R) (hs : Mass S) (hv : (R+S) (sq a) ≤ a*(1-a))
    (hd : S (fun x => x) ≤ D/2) :
    D*√D/N*S (fun _ => 1) ≤ √D := by
  let b := D*√D/N
  obtain ⟨bp,bal⟩ := s.slope h
  obtain ⟨_,rd⟩ := s.range h
  have sn := hs.nonneg (fun _ => 1) (fun _ _ => zero_le_one)
  have a₁ := included (S := S) hr (fun x => a-x)
  have e : (fun x : ℝ => (a-x)^2) = sq a := by
    funext x
    unfold sq
    ring
  rw [e] at a₁
  have a₂ := hs.young bp (fun x => a-x) (show S (fun x => (a-x)^2) ≤ b*√D by
    rw [e];exact a₁.trans (hv.trans_eq s.radius.symm))
  rw [hs.sub,hs.const] at a₂
  have f : a * S (fun _ => 1) ≤ D := by
    linarith only [a₂,rd,hd,mul_le_mul_of_nonneg_right bal sn]
  apply le_of_mul_le_mul_left _ s.hd
  have x : D * b ≤ a * √D := by
    unfold b
    rw [← mul_div_assoc,div_le_iff₀ s.hn]
    linarith only [mul_le_mul_of_nonneg_right s.sq_le (sqrt_nonneg D),
      congrArg (fun z : ℝ => z*√D) s.mean]
  change D*(b*S (fun _ => 1)) ≤ _
  linarith only [mul_le_mul_of_nonneg_right x sn,
    mul_le_mul_of_nonneg_right f (sqrt_nonneg D)]

theorem center (s : Units N k a D) (v : Mass A)
    (he : A (fun x => x) = k)
    (ht : A (cut u) = N*m) (hm : 0 < m) (hma : m ≤ a) :
    A (fun x => (a/m*cut u x-x)^2) ≤ A (sq a) := by
  have z : A (fun x => a/m*cut u x-x) = 0 := by
    rw [v.sub,v.scale,ht,he,← s.mean]
    field_simp
    ring
  have j := v.mono (f := fun x => (a/m*cut u x-x)^2)
    (g := fun x => sq a x + 2*(u*(a/m)-a)*(a/m*cut u x-x)) (by
      intro x hx
      simp only [cut,sq,mul_comm (a/m) (min x u)]
      exact truncate_sq hx.1 hm hma u)
  rw [v.add,v.scale,z,mul_zero,add_zero] at j
  exact j

theorem live_level (s : Units N k a D) (h : 4 ≤ D)
    (hr : Mass R) (hs : Mass S) (hv : (R+S) (sq a) ≤ a*(1-a))
    (he : (R+S) (fun x => x) = k)
    (hd : S (fun x => x) ≤ D/2) (hu : 0 ≤ u) :
    (1-(S (fun x => x)+√D)/k)*(R+S) (cut u) ≤ R (cut u) := by
  let J := R+S
  let m := J (cut u)/N
  have v := total_mass hr hs
  have t : (R+S) (cut u) = N*m := by
    unfold m J
    rw [mul_div_cancel₀ _ s.hn.ne']
  have z := hr.nonneg (cut u) (fun _ hx => le_min hx.1 hu)
  rcases le_or_gt m 0 with hm|hm
  · have n := v.nonneg (cut u) (fun _ hx => le_min hx.1 hu)
    have e := le_antisymm (t.trans_le (mul_nonpos_of_nonneg_of_nonpos s.hn.le hm)) n
    rw [e,mul_zero]
    exact z
  have ma : m ≤ a := by
    apply le_of_mul_le_mul_left _ s.hn
    rw [s.mean,← t,← he]
    exact v.mono (fun _ _ => min_le_left _ _)
  have zz := center s v he t hm ma
  let g := fun x => a/m*cut u x-x
  have cost := hs.young (s.slope h).1 g
    ((included (S := S) hr g).trans (zz.trans (hv.trans_eq s.radius.symm)))
  unfold g at cost
  rw [hs.sub,hs.scale] at cost
  have span := time_estimate s h hr hs hv hd
  have lim : a/m*S (cut u) ≤ S (fun x => x)+√D := by
    linarith only [cost,span]
  have e : S (cut u) ≤ (S (fun x => x)+√D)/k*(R+S) (cut u) := by
    have b := mul_le_mul_of_nonneg_right lim (show 0 ≤ m/a from div_nonneg hm.le s.ha.le)
    rw [t,← s.mean]
    have aa := s.ha
    have nn := s.hn
    convert b using 1 <;> field_simp
    all_goals ring
  rw [sub_mul,one_mul]
  simp only [Pi.add_apply] at e ⊢
  linarith only [e]

end
end Prophet58.Virtual
