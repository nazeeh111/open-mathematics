import Prophet58.VirtualTree

/-! A scale, a normalized layer, and a quadratic comparison. -/
namespace Prophet58.Virtual
noncomputable section
open Real Set

variable {N k a D b d u m : ℝ} {R S A : Functional}

/-- N positions, k slots, a = k/N and D² = k(1-a). -/
structure Units (N k a D : ℝ) : Prop where
  hn : 0 < N
  hk : 0 < k
  ha : 0 < a
  hu : a < 1
  hd : 0 < D
  mean : N*a = k
  var : D^2 = k*(1-a)

theorem Units.sq_le (s : Units N k a D) : D^2 ≤ k :=
  s.var.trans_le (mul_le_of_le_one_right s.hk.le (sub_le_self _ s.ha.le))

theorem Units.variance (s : Units N k a D) : N*(a*(1-a)) = D^2 := by
  rw [← mul_assoc,s.mean,s.var]

theorem Units.slope (s : Units N k a D) (h : 4 ≤ D) :
    0 < D*√D/N ∧ D*√D/N ≤ a/2 := by
  have x := s.hd
  have y := s.hn
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ y]
  have v : 2 ≤ √D := le_sqrt_of_sq_le (by linarith only [h])
  have w : 2*√D ≤ D := by
    simpa only [mul_self_sqrt x.le] using mul_le_mul_of_nonneg_right v (sqrt_nonneg D)
  have q := mul_le_mul_of_nonneg_left w x.le
  linarith only [q,s.sq_le,s.mean]

theorem Units.radius (s : Units N k a D) :
    (D*√D/N)*√D = a*(1-a) := by
  rw [div_mul_eq_mul_div,mul_assoc,mul_self_sqrt s.hd.le,div_eq_iff s.hn.ne']
  linarith only [s.variance]

theorem Units.range (s : Units N k a D) (h : 4 ≤ D) :
    0 < √D ∧ 2*√D ≤ D := by
  have v : 2 ≤ √D := le_sqrt_of_sq_le (by linarith only [h])
  refine ⟨by linarith only [v],?_⟩
  simpa only [mul_self_sqrt s.hd.le] using mul_le_mul_of_nonneg_right v (sqrt_nonneg D)

theorem Mass.young (hS : Mass S) (hb : 0 < b) (f : ℝ → ℝ)
    {r : ℝ} (h : S (fun x => (f x)^2) ≤ b*r) :
    2*S f ≤ b*S (fun _ => 1)+r := by
  have pointwise (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) :
      (2*b)*f x ≤ b^2+(f x)^2 := by nlinarith only [sq_nonneg (b-f x)]
  have z := hS.mono (f := fun x => (2*b)*f x) (g := fun x => b^2+(f x)^2) pointwise
  rw [hS.scale,hS.add,hS.const] at z
  apply le_of_mul_le_mul_left _ hb
  linarith only [z,h]

theorem truncate_sq {p : ℝ} (hp : 0 ≤ p) (hm : 0 < m) (hma : m ≤ a) (u : ℝ) :
    let y := min p u * (a/m)
    (y-p)^2 ≤ (p-a)^2+2*(u*(a/m)-a)*(y-p) := by
  dsimp only
  rcases le_total p u with h|h
  · rw [min_eq_left h]
    have r : 1 ≤ a/m := (one_le_div hm).mpr hma
    have n := mul_le_mul_of_nonneg_right h (zero_le_one.trans r)
    have l := le_mul_of_one_le_right hp r
    nlinarith only [sq_nonneg (p*(a/m)-a),mul_nonneg (sub_nonneg.mpr n) (sub_nonneg.mpr l)]
  · rw [min_eq_right h]
    nlinarith only [sq_nonneg (u*(a/m)-a)]

end
end Prophet58.Virtual
