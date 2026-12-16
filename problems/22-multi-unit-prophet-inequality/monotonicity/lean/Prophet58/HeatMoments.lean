import Prophet58.HeatBeta

/-! The centered fourth moment under the pooled measure is at most
3.01 times N times the square of the variance bound. -/
namespace Prophet58.Heat
noncomputable section
open Real
variable {N a s h : ℝ} {k m : ℕ}

private theorem fourth_bound {m₂ m₃ m₄ : ℝ}
    (hn : 0 < N) (ha : 0 < a) (hb : a < 1) (hs : N*s^2=a*(1-a))
    (he : N*h^2*(a*(1-a))=1) (hu : h^2 ≤ 1/2500)
    (h₂ : (N+1)*m₂=a*(1-a)*N)
    (h₃ : (N+2)*m₃=2*(1-2*a)*m₂)
    (h₄ : (N+3)*m₄=3*(a*(1-a)*m₂+(1-2*a)*m₃)) :
    m₄ ≤ 301/100*N*s^4 := by
  have b := sub_pos.mpr hb
  have v : 0 ≤ m₂ := nonneg_of_mul_nonneg_right
    ((show (0:ℝ) ≤ a*(1-a)*N by positivity).trans h₂.ge) (by positivity : 0 < N+1)
  have z : m₂ ≤ a*(1-a) := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h₂,v]
  have w : (1-2*a)^2 ≤ 1 := by linarith only [mul_pos ha b]
  have l : (1-2*a)*m₃ ≤ 2*h^2*(a*(1-a))*m₂ := by
    apply le_of_mul_le_mul_left _ (show 0 < N+2 by positivity)
    linarith only [congrArg (fun u => (1-2*a)*u) h₃,
      congrArg (fun u => u*m₂) he,mul_le_mul_of_nonneg_right w v,
      mul_nonneg (mul_nonneg (sq_nonneg h) (mul_pos ha b).le) v]
  have i : 3*(a*(1-a)*m₂+(1-2*a)*m₃) ≤ 301/100*(a*(1-a))^2 := by
    have p := mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_pos ha b).le v)
    linarith only [l,p,mul_le_mul_of_nonneg_left z (mul_pos ha b).le,
      sq_nonneg (a*(1-a))]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N+3 by positivity)
  rw [h₄]
  refine i.trans ?_
  rw [← hs]
  linarith only [show (0:ℝ) ≤ N*s^4 by positivity]

theorem fourth_central (hN : N=(k:ℝ)+m+3) (ha : 0 < a) (hb : a < 1)
    (hk : N*a=k+1) (hs : N*s^2=a*(1-a)) (he : N*h^2*(a*(1-a))=1)
    (hh : 0 < h) (hu : h ≤ 1/50) :
    central k m a 4 ≤ 301/100*N*s^4 := by
  have hn : 0 < N := by rw [hN];positivity
  have o : central k m a 1=0 := central_one (by rw [← hN];exact hk)
  have e : central k m a 0=N := (central_zero k m a).trans hN.symm
  have u := central_step hN hk 0
  have v := central_step hN hk 1
  have w := central_step hN hk 2
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_add, Nat.reduceAdd] at u v w
  rw [e] at u
  rw [o] at u v
  exact fourth_bound (m₂ := central k m a 2) (m₃ := central k m a 3)
    hn ha hb hs he (by nlinarith only [hh,hu])
    (by linarith only [u]) (by linarith only [v]) (by linarith only [w])

end
end Prophet58.Heat
