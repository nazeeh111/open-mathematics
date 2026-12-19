import Prophet58.ScoreSize

/-! A uniform upper bound for every adjacent difference of infima.
This estimate bounds the size of a decrease. It does not assert its sign. -/

namespace Prophet58
noncomputable section
open Real Set Threshold
set_option maxHeartbeats 3000000
namespace Score

variable {N K M v r y P Q L : ℝ}

theorem units (hk : 0 < K) (hn : 1 < N) (hm : 1 < M)
    (hy : 0 < y) (bds : Ready M N r y P) (hd : (N-1)*P ≤ N*Q)
    (hs : L^2*(M-1) = r*N*K)
    (u : N*Q*(v-r) ≤ y*L/2) :
    (N-1)*(v-r) ≤ 2*√(K/(N*M)) := by
  have np : 0 < N := zero_lt_one.trans hn
  have mp : 0 < M := zero_lt_one.trans hm
  obtain ⟨b,hb,hp,ht⟩ := bds
  let a := √(K/(N*M))
  have ha : 0 < a := by unfold a;positivity
  have ae : a^2*(N*M) = K := by
    unfold a
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have l : L ≤ 4*b*N*a := by
    have ll : L^2 ≤ (4*b*N*a)^2 := by
      apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr hm) mp)
      have q := mul_le_mul_of_nonneg_right ht (mul_pos np hk).le
      have g := congrArg (fun t : ℝ => 16*b^2*N*(M-1)*t) ae
      have h := congrArg (fun t : ℝ => t*M) hs
      dsimp only at g h
      linarith only [q,g,h]
    exact le_of_sq_le_sq ll (by positivity)
  rcases le_total v r with p|p
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn.le)
      (sub_nonpos.mpr p)) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < b*N*y by positivity)
  have c := (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hn.le)).trans hd
  change b*N*y*((N-1)*(v-r)) ≤ b*N*y*(2*a)
  linarith only [u,mul_le_mul_of_nonneg_left l hy.le,
    mul_le_mul_of_nonneg_right c (sub_nonneg.mpr p)]

theorem multi (k m : ℕ) :
    ((k:ℝ)+m+2)*(val (k+1) (k+m+2)-val (k+1) (k+m+3)) ≤
      2*√(((k:ℝ)+1)/((k+m+3:ℝ)*(m+2))) := by
  obtain ⟨A⟩ := maximizer k (m+1)
  let N := (k:ℝ)+m+3
  let r := val (k+1) (k+m+3)
  have np : 1 < N := by
    unfold N
    linarith only [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) m]
  have rp : 0 < r := by
    unfold r
    rw [show k+m+3=k+(m+1)+2 by omega]
    exact (value_interval _ _).1
  let L := √(r*N*((k:ℝ)+1)/((m:ℝ)+1))
  have p : 0 < N := zero_lt_one.trans np
  have lp : 0 < L := by unfold L;positivity
  have sq : L^2*((m:ℝ)+1) = r*N*((k:ℝ)+1) := by
    unfold L
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have h := half A (N:=N) (r:=r) lp rfl rfl sq
  have d := delete k m A.cont A.mono
  have eq : (k:ℝ)+m+2=N-1 := by unfold N;ring
  rw [eq] at d ⊢
  exact units (N:=N) (M:=(m:ℝ)+2) (K:=(k:ℝ)+1) (L:=L) (r:=r) (by positivity) np (by linarith only [Nat.cast_nonneg (α:=ℝ) m])
    (good A).pos (ready A rfl) d
    (by rw [show (m:ℝ)+2-1=m+1 by ring];exact sq) h

theorem single (k : ℕ) :
    ((k:ℝ)+1)*(val (k+1) (k+1)-val (k+1) (k+2)) ≤
      2*√(((k:ℝ)+1)/((k:ℝ)+2)) := by
  obtain ⟨A⟩ := maximizer k 0
  have g := good A
  have root : dp A.f (k+1+1) (k+1) = 1 := A.root
  have c := time_mono g.cont endpt g.pos (k+1) (k+1)
  rw [enough g.cont endpt g.top _ _ le_rfl,Nat.cast_succ,root] at c
  have v := supply_mono k 0 A.cont continuous_const g.top
  rw [supply_const,Nat.cast_zero,add_zero] at v
  have w : ((k:ℝ)+1)/((k:ℝ)+2) ≤ val (k+1) (k+2) := by
    rw [show k+2=k+0+2 by omega,A.sharp,←one_div,
        div_le_div_iff₀ (by positivity) A.fee_pos]
    linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ (k:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right c (show 0 ≤ (k:ℝ)+2 by positivity)]
  have h : ((k:ℝ)+1)*(1-val (k+1) (k+2)) ≤ ((k:ℝ)+1)/((k:ℝ)+2) := by
    rw [div_le_iff₀ (by positivity)] at w
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ (k:ℝ)+1 by positivity)]
  have t : √(((k:ℝ)+1)/((k:ℝ)+2)) ≤ 1 := by
    rw [sqrt_le_one,div_le_iff₀ (by positivity)]
    linarith
  rw [full_val]
  refine h.trans ?_
  have b := mul_le_mul_of_nonneg_left t (sqrt_nonneg (((k:ℝ)+1)/((k:ℝ)+2)))
  rw [mul_self_sqrt (by positivity)] at b
  linarith only [b,sqrt_nonneg (((k:ℝ)+1)/((k:ℝ)+2))]

end Score

namespace IID
variable {k T : ℕ}

/-- The scale is the same as in the all-capacity lower estimate. -/
theorem score_upper (hk : 1 ≤ k) (ht : k ≤ T) :
    ratioInf k T-ratioInf k (T+1) ≤ 2/(T:ℝ) * √((k:ℝ)/((T+1:ℝ)*(T+1-k))) := by
  rw [original ht,original (show k ≤ T+1 by omega),div_mul_eq_mul_div,
      le_div_iff₀ (Nat.cast_pos.mpr (hk.trans ht)),mul_comm]
  obtain ⟨i,e⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  subst k
  rcases eq_or_lt_of_le ht with h|h
  · subst T
    push_cast
    rw [show (i:ℝ)+1+1-(i+1)=1 by ring,mul_one,show (i:ℝ)+1+1=i+2 by ring]
    exact Score.single i
  obtain ⟨j,e⟩ : ∃ j, T=i+j+2 := ⟨T-(i+2),by omega⟩
  subst T
  push_cast
  rw [show (i:ℝ)+j+2+1=i+j+3 by ring,show (i:ℝ)+j+3-(i+1)=j+2 by ring]
  exact Score.multi i j

theorem score_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hk : 1 ≤ k) (ht : k ≤ T) :
    seededValue ν k T-seededValue ν k (T+1) ≤
      2/(T:ℝ)*√((k:ℝ)/((T+1:ℝ)*(T+1-k))) := by
  rw [seeded_original,seeded_original]
  exact score_upper hk ht

end IID
end
end Prophet58
