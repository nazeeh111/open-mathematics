import Comparison.Path
import Comparison.Bill

/-! All amounts in the quote are in millionths. The same price test
can be used for a zero requested saving or a positive one. -/
namespace Prophet58.Support
open Channel

structure Quote where
  height : ℕ
  fee : ℕ
  rate : ℕ
  dlo : ℕ
  dhi : ℕ
  loss : ℕ

namespace Quote

def good (q : Quote) (r : Region) (p : Tariffs) (saving : ℕ) : Bool :=
  allow r.band.high r.B q.dlo q.dhi q.loss &&
  bill r.band.low r.B p.deg p.mu q.fee &&
  decide (p.deg+1 ≤ r.B ∧
    S^2*r.band.high ≤ q.rate*S*r.band.high + q.loss*q.dlo ∧
    (q.height+saving)*S + q.rate*q.fee ≤ q.loss*S)

noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {r : Region} {p : Tariffs} {q : Quote} {saving k m u : ℕ} {ss : List Slice} {d : ℝ}

theorem rate_bound {C D K ρ : ℕ} (hk : 0 < K)
    (h : S^2*K ≤ ρ*S*K+C*D) :
    1 - (C:ℝ)/S * ((D:ℝ)/(S*(K:ℝ))) ≤ (ρ:ℝ)/S := by
  have sp := S_pos
  have kp := (Nat.cast_pos (α:=ℝ)).mpr hk
  have a := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add] at a
  field_simp
  rw [div_le_div_iff₀ (by positivity) sp]
  linarith only [mul_le_mul_of_nonneg_right a sp.le]

theorem price_bound (h : (q.height+saving)*S + q.rate*q.fee ≤ q.loss*S)
    (e : 1/d ≤ (saving:ℝ)/S) :
    (q.height:ℝ)/S + (q.rate:ℝ)/S * (q.fee/S) ≤ (q.loss:ℝ)/S - 1/d := by
  have sp := S_pos
  have a := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_mul,Nat.cast_add] at a
  refine le_trans ?_ (sub_le_sub_left e _)
  field_simp
  rw [div_le_div_iff₀ (by positivity) sp]
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (S:ℝ))]

theorem cash {V A B Y H F E X R G L D : ℝ}
    (h : V ≤ R*H) (a : 0 ≤ A*B) (y : Y ≤ E)
    (b : A*B ≤ R*F) (en : 0 ≤ E)
    (s : H+E*F ≤ G-1/d) (u : G ≤ L)
    (p : 0 ≤ H+E*F) (r0 : 0 ≤ R) (w : R ≤ X*D) :
    V + A*(Y*B) ≤ X*(D*L-D/d) := by
  calc
    _ ≤ R*H + E*(R*F) := by
      rw [mul_left_comm A]
      exact add_le_add h ((mul_le_mul_of_nonneg_right y a).trans
        (mul_le_mul_of_nonneg_left b en))
    _ = R*(H+E*F) := by ring
    _ ≤ X*D*(L-1/d) := mul_le_mul w (s.trans (sub_le_sub_right u _)) p (r0.trans w)
    _ = _ := by ring

def Paid (d : ℝ) (k m : ℕ) : Prop :=
  ∃ (j : ℕ) (h μ : ℝ) (W : ℕ → ℝ → ℝ), j ≤ m+1 ∧ Bound k m j h μ W ∧
    W (m+2) 0 + factor (k+1) (m+2) μ j *
      ((1 - Moment.estimate (k+1) (m+2) / (k+1)) * moment k m j) ≤
      h * (Moment.estimate (k+1) (m+2) - Prophet58.scale k m / d)

theorem paid (check : Path.valid r p q.height u ss = true) (h : q.good r p saving = true)
    (e : 1/d ≤ (saving:ℝ)/S)
    (kl : r.band.low ≤ k+1) (ku : k+1 ≤ r.band.high)
    (ml : r.B ≤ m+2) (mu : m+2 ≤ r.L+1) :
    Paid d k m := by
  have z := check
  simp only [Path.valid,Bool.and_eq_true] at z
  obtain ⟨l,_,bl,_,a,R,_⟩ := Region.specifications z.1.1.1
  have lp : 1 ≤ r.band.low := by omega
  have kp : (5:ℝ) ≤ k+1 := by exact_mod_cast (show 5 ≤ k+1 by omega)
  have km : (k:ℝ)+1 ≤ r.band.high := by exact_mod_cast ku
  have mm : (r.B:ℝ) ≤ m+2 := by exact_mod_cast ml
  have sp := S_pos
  have bp : (0:ℝ) < r.B := Nat.cast_pos.mpr (by omega)
  have rs := Band.scale_pos (b:=r.band) R
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨lo,t⟩,deg,rho,tol⟩ := h
  obtain ⟨W,ok,g⟩ := Path.bound check kl ku ml mu
  refine ⟨p.deg,_,_,W,by omega,ok,?_⟩
  have y := (allow_estimate lo kp km mm).trans (rate_bound (by omega) rho)
  have b := bill_scaled lp kl deg ml t rs.le
  have j := allow_target lo kp km mm
  have sz : Prophet58.scale k m = Affine.size (k+1) (m+2) := by
    unfold Prophet58.scale Affine.size
    rw [show (k:ℝ)+m+3=(k+1:ℝ)+(m+2:ℝ) by ring]
  have w : r.band.scaleX ≤ Path.stretch r (k+1) * Affine.size (k+1) (m+2) := by
    have t0 := unitStep_bound (div_pos (show (0:ℝ) < r.anchor from Nat.cast_pos.mpr a) sp)
      bp mm (show 0 < (k:ℝ)+1 by positivity)
    have t1 := mul_le_mul_of_nonneg_left t0 rs.le
    unfold Path.stretch Region.stride
    rw [Nat.cast_succ]
    unfold Band.scaleX at t1 ⊢
    linarith only [t1]
  have ch : 0 ≤ factor (k+1) (m+2) (p.amount r.band) p.deg * moment k m p.deg := by
    have t0 := ok.free
    exact mul_nonneg (by unfold factor; positivity) (moment_positive k m p.deg).le
  rw [sz]
  exact cash g ch y b (by positivity) (price_bound tol e) j (by positivity) rs.le w

end
end Quote
end Prophet58.Support

