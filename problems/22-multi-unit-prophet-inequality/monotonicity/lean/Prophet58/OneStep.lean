import Prophet58.OneWeights

/-! Two draws start strictness. Subsequent draws preserve it. -/

namespace Prophet58.One
noncomputable section
open Real

variable {n i j u v r x g A B H : ℝ}

def relation (n r x : ℝ) :=
  r=0 ∨ (0 < r ∧ 0 < x ∧ n*log r=(n-1)*log x)

theorem two (hn : 1 < n) (hj : j=n-1)
    (hu : 0 < u) (hv : 0 < v) (e : n*log v ≤ j*log u)
    (h : relation n r x) (hx : 0 ≤ x) (hp : 0 < B)
    (hg : 0 ≤ g) (hc : g ≤ B) (ht : g=B → r < 1) :
    n*v*(g+r*B) < 2*B+j*u*(g+x*B) := by
  have jp : 0 < j := by linarith
  have jk : j < n := by linarith
  have ha := amgm jp.le jk.le hu hv e
  have hb : n*(v*r) ≤ 1+j*(u*x) := by
    rcases h with h|⟨hr,hx',he⟩
    · rw [h,mul_zero,mul_zero]; positivity
    have d : n*log (v*r) ≤ j*log (u*x) := by
      rw [log_mul hv.ne' hr.ne',log_mul hu.ne' hx'.ne']
      linarith only [e,he,congrArg (· * log x) hj]
    exact (amgm jp.le jk.le (mul_pos hu hx') (mul_pos hv hr) d).trans_eq (by linarith)
  have ha' : n*v ≤ 1+j*u := by linarith only [hj,ha]
  have p := mul_le_mul_of_nonneg_right ha' hg
  have q := mul_le_mul_of_nonneg_right hb hp.le
  by_contra! bad
  have w : g=B := le_antisymm hc (by linarith only [bad,p,q])
  have v1 := amgm_eq jp jk hu hv e (by
    apply mul_right_cancel₀ (show g ≠ 0 by rw [w];exact hp.ne')
    linarith only [bad,w,p,q,congrArg (· * g) hj])
  rcases h with a|⟨hr,hy,hlog⟩
  · rw [a,zero_mul,add_zero] at bad
    linarith only [bad,p,w,hp,mul_nonneg (mul_nonneg jp.le hu.le) (mul_nonneg hx hp.le)]
  have d : n*log (v*r) ≤ j*log (u*x) := by
    rw [log_mul hv.ne' hr.ne',log_mul hu.ne' hy.ne']
    linarith only [e,hlog,congrArg (· * log x) hj]
  have b := amgm_eq jp jk (mul_pos hu hy) (mul_pos hv hr) d (by
    apply mul_right_cancel₀ hp.ne'
    linarith only [bad,p,w,q,congrArg (· * B) hj])
  exact (ht w).ne (by simpa only [v1.1,one_mul] using b.1)

theorem more (hi : 0 ≤ i) (hj : 0 ≤ j) (hn : i+j=n)
    (hu : 0 < u) (hv : 0 < v) (e : n*log v ≤ j*log u)
    (h : relation n r x) (hx : 0 ≤ x) (hp : 0 < B)
    (hg : 0 ≤ g) (ha : 0 ≤ A) (hb : g+x*A ≤ B)
    (ih : ∀ t s : ℝ, 0 < t → 0 < s → n*log s ≤ (j+1)*log t →
      n*s*H < i*A+(j+1)*t*B) :
    n*v*(g+r*H) < (i+1)*B+j*u*(g+x*B) := by
  have a := mul_le_mul_of_nonneg_right
    (amgm hj (by linarith only [hi,hn]) hu hv e) hg
  have b := mul_le_mul_of_nonneg_left hb hi
  rcases h with h|⟨hr,hx',he⟩
  · rw [h,zero_mul,add_zero]
    linarith only [a,b,hp,mul_nonneg hi (mul_nonneg hx ha),
      mul_nonneg (mul_nonneg hj hu.le) (mul_nonneg hx hp.le),congrArg (· * g) hn]
  obtain ⟨t,s,ht,hs,d,w,ee⟩ := propagate hj hu hv hr hx' he e
  have z := mul_lt_mul_of_pos_left (ih t s ht hs ee) hx'
  linarith only [a,b,z,congrArg (· * B) w,congrArg (· * (n*H)) d,congrArg (· * g) hn]

end
end Prophet58.One
