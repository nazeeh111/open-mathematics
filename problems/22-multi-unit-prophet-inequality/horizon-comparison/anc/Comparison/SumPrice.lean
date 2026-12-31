import Comparison.Ordinates

/-! Combining mixed terms before applying the price. -/
namespace Prophet58.Support.Ordinates
noncomputable section
open Set Channel Channel.Form
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {n i m : ℕ} {t l : ℝ} {w : Tariffs} {b : Band}
  {x y : Ordinates} {F G : ℕ → ℝ → ℝ}

theorem Bounds.rewrite (h : Bounds n x F) (e : ∀ i t, F i t = G i t) : Bounds n x G := by
  rwa [← show F = G from funext (fun i => funext (e i))]

theorem prices {f g : ℕ → ℝ} {r s : Form} {i : ℕ}
    (a : Realizes (n+1) r f) (c : Realizes (n+1) s g)
    (hw : w.valid = true) (hr : 0 < b.R) (hm : 0 < m)
    (h : fits (n+1) (m*TestBlock.den b) r s (lines w.rates) = true)
    (hi : i < n+1) (hl : 0 ≤ l) :
    f i + l*g i ≤ 2*(S:ℝ)^2*(m*w.amount b*l^(w.deg+1)) := by
  let D : ℝ := ((m*TestBlock.den b:ℕ):ℝ)
  have hd : 0 < m*TestBlock.den b := by
    unfold TestBlock.den S U
    positivity
  have dp : 0 < D := Nat.cast_pos.mpr hd
  have aa : Realizes (n+1) r (fun i => D*(f i/D)) :=
    a.transform fun i _ => (mul_div_cancel₀ (f i) dp.ne').symm
  have cc : Realizes (n+1) s (fun i => D*(g i/D)) :=
    c.transform fun i _ => (mul_div_cancel₀ (g i) dp.ne').symm
  have z := fits_sound (A:=fun i => f i/D) (B:=fun i => g i/D)
    (ps:=w.rates) (d:=w.deg) (μ:=w.mu) hd aa cc hw h hi hl
  rw [← mul_div_assoc,← add_div,div_le_iff₀ dp] at z
  refine z.trans_eq ?_
  simp only [D,TestBlock.den,Tariffs.amount,Band.scaleX,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem sound (a : Bounds n x F) (c : Bounds n y G) (hw : w.valid = true)
    (hr : 0 < b.R) (hm : 0 < m)
    (h : check n (m*TestBlock.den b) x y w = true)
    (hi : i < n) (ht : t ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l) :
    F i t + l*G i t ≤ m*w.amount b*l^(w.deg+1) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨f,p,ap,bp,hp⟩ := a h.1.1.1
  obtain ⟨g,q,aq,bq,hq⟩ := c h.1.1.2
  have left := prices ap aq hw hr hm h.1.2 (show i<n+1 by omega) hl
  have mid := prices bp bq hw hr hm h.2 (show i<n+1 by omega) hl
  have right := prices ap aq hw hr hm h.1.2 (show i+1<n+1 by omega) hl
  have all := (quad_mono ht left mid right).trans_eq (quad_constant _ t)
  have p0 : 0 < 2*(S:ℝ)^2 := by have := S_pos; positivity
  apply le_of_mul_le_mul_left _ p0
  have e := hp i hi t ht
  have d := mul_le_mul_of_nonneg_left (hq i hi t ht) hl
  unfold quad at all e d
  linarith only [all,e,d]

end
end Prophet58.Support.Ordinates
