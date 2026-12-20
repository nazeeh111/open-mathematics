import Prophet58.CoinMargin

/-! The analytic strip of the deletion comparison. -/
namespace Prophet58.Coin
noncomputable section
open Real

def zone (k T : ℕ) : Prop :=
  let M := T+1-k
  13 ≤ M ∧ 8*M ≤ k ∧ (57 ≤ M ∨ 8*M+640 ≤ k)

def gain (k T : ℕ) :=
  √(k*((T:ℝ)+1-k)/((T:ℝ)+1)) / (4000*((T:ℝ)+1-k)*T)

theorem positive {k T : ℕ} (hk : 0 < k) (hn : k ≤ T) :
    0 < gain k T := by
  have p : 0 < T := hk.trans_le hn
  have d : (k:ℝ) ≤ T := by exact_mod_cast hn
  have m : 0 < (T:ℝ)+1-k := by linarith only [d]
  unfold gain;positivity

theorem stripe {k T : ℕ} (hk : 0 < k) (h : zone k T) :
    ∃ i j, k=i+1 ∧ T=i+j+2 ∧ 13 ≤ j+2 ∧ 8*(j+2) ≤ i+1 ∧
      (57 ≤ j+2 ∨ 8*(j+2)+640 ≤ i+1) := by
  unfold zone at h
  dsimp only at h
  exact ⟨k-1,T+1-k-2,by omega,by omega,by omega,by omega,by omega⟩

theorem explicit (grid : Moment.Jet.cover 8 0 0 2 = true)
    (fta : ∀ f : Polynomial ℂ, 0 < f.degree → ∃ z : ℂ, Polynomial.IsRoot f z)
    {k m : ℕ} (hm : 13 ≤ m+2) (hu : 8*(m+2) ≤ k+1)
    (h : 57 ≤ m+2 ∨ 8*(m+2)+640 ≤ k+1) :
    (Prophet58.scale k m/4000) / ((m+2:ℝ)*(k+m+2:ℝ)) <
      val (k+1) (k+m+2) - val (k+1) (k+m+3) := by
  obtain ⟨C⟩ := calibration k m
  have v := margin grid C hm hu h (cost_bound fta hm C.valid)
  have u : 0 ≤ Prophet58.scale k m/4000 := by unfold Prophet58.scale;positivity
  have e : (m:ℝ)+2 ≤ (m+2:ℝ)*(k+m+2:ℝ) := by
    exact le_mul_of_one_le_right (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) m])
  have t := (div_le_div_of_nonneg_left u (by positivity) e).trans_lt
    (div_lt_div_of_pos_right v (by positivity))
  have r := lt_min (div_lt_div_of_pos_right v (by positivity : 0 < (m+2:ℝ)*(k+m+2:ℝ))) t
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_right r _).trans_le
    (by rw [add_comm]; exact C.comparison))

theorem transfer (grid : Moment.Jet.cover 8 0 0 2 = true)
    (fta : ∀ f : Polynomial ℂ, 0 < f.degree → ∃ z : ℂ, Polynomial.IsRoot f z)
    {k T : ℕ} (hk : 0 < k) (h : zone k T) :
    gain k T < val k T-val k (T+1) := by
  obtain ⟨i,j,rfl,rfl,hm,hu,x⟩ := stripe hk h
  unfold gain
  push_cast
  rw [show (i:ℝ)+j+2+1-(i+1)=j+2 by ring,
    show (i:ℝ)+j+2+1=i+j+3 by ring]
  have v := explicit grid fta hm hu x
  apply lt_of_eq_of_lt _ v
  unfold Prophet58.scale
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Prophet58.Coin
