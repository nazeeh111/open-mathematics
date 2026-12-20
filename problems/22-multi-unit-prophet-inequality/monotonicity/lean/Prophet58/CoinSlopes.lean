import Prophet58.CoinLaw

/-! Each new slope is a convex combination of the preceding slope
and the slope of the previous premium at the old child. -/
namespace Prophet58.Coin.Grid
noncomputable section
variable {m : ℕ} (G : Grid m) {b i : ℕ}

def slope (b i : ℕ) := (G.premium b (i+1)-G.premium b i)/G.δ

theorem initial (b : ℕ) : G.premium b 0 = 0 := by
  simp [premium,pgf,on_one,above_dirac]

theorem free (hi : i ≤ G.N) : G.premium 0 i = G.x i := by
  rw [premium,show above 0=count by funext n; exact above_zero n]
  exact (G.moments hi).2

theorem rise (b i : ℕ) :
    G.δ*G.slope b i = G.premium b (i+1)-G.premium b i :=
  mul_div_cancel₀ _ G.hp.ne'

theorem line (hi : i < G.N) (b : ℕ) :
    G.width i * G.slope (b+1) i =
      G.premium b (G.L (i+1))-G.premium (b+1) i := by
  have e : G.premium (b+1) (i+1) =
      (1-G.chance i)*G.premium (b+1) i + G.chance i*G.premium b (G.L (i+1)) := by
    unfold premium
    rw [pgf,recursion]
  have t : G.δ*G.slope (b+1) i =
      G.chance i*(G.premium b (G.L (i+1))-G.premium (b+1) i) := by
    rw [rise,e];ring
  apply mul_left_cancel₀ G.hp.ne'
  rw [mul_left_comm,t,← mul_assoc,mul_comm (G.width i),normalize _ hi]

theorem origin (b : ℕ) : G.slope (b+1) 0 = 0 := by
  have a := G.line G.first b
  have l := Nat.eq_zero_of_le_zero (G.lag 0)
  rw [l,initial,initial,sub_zero] at a
  exact (mul_eq_zero.mp a).resolve_left (G.width_pos G.first).ne'

theorem slopes_link (hi : i+1 < G.N) (b : ℕ) :
    G.width (i+1)*G.slope (b+1) (i+1) =
      G.gap i*G.slope (b+1) i +
      (G.x (G.L (i+1+1))-G.x (G.L (i+1)))*G.slope b (G.L (i+1)) := by
  have e := G.line (by omega : i < G.N) b
  rw [width_eq,add_mul,rise] at e
  have u : G.premium b (G.L (i+1+1))-G.premium b (G.L (i+1)) =
      (G.x (G.L (i+1+1))-G.x (G.L (i+1)))*G.slope b (G.L (i+1)) := by
    obtain ⟨l,h⟩ := G.order _ hi
    rcases (show G.L (i+1+1)=G.L (i+1) ∨ G.L (i+1+1)=G.L (i+1)+1 by omega) with r|r
    · rw [r,sub_self,sub_self,zero_mul]
    · rw [r,x_next,add_sub_cancel_left,rise]
  rw [G.line hi]
  linarith only [e,u]

structure Curve (G : Grid m) (b : ℕ) : Prop where
  bounds : ∀ i, i < G.N → 0 ≤ G.slope b i ∧ G.slope b i ≤ 1
  ordered : ∀ i, i+1 < G.N → G.slope b i ≤ G.slope b (i+1)

theorem next_slope (H : G.Curve b) (hi : i+1 < G.N)
    (prev : G.slope (b+1) i ≤ G.slope b (G.L (i+1))) :
    G.slope (b+1) i ≤ G.slope (b+1) (i+1) ∧
    G.slope (b+1) (i+1) ≤ G.slope b (G.L (i+1+1)) := by
  have e := G.slopes_link hi b
  have hw : G.width (i+1) = G.gap i + (G.x (G.L (i+1+1))-G.x (G.L (i+1))) := by
    unfold width gap; ring
  obtain ⟨l,h⟩ := G.order _ hi
  have v := G.width_pos hi
  have u := G.inc l
  have z := G.lag i
  constructor
  · apply le_of_mul_le_mul_left _ v
    rw [e,hw,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr u))
  · apply le_trans (b := G.slope b (G.L (i+1)))
    · apply le_of_mul_le_mul_left _ v
      rw [e,hw,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left prev (G.gap_nonneg (by omega))) le_rfl
    · rcases (show G.L (i+1+1)=G.L (i+1) ∨ G.L (i+1+1)=G.L (i+1)+1 by omega) with r|r
      · rw [r]
      · rw [r]
        exact H.ordered _ (by omega)

theorem curve (b : ℕ) : G.Curve b := by
  induction b with
  | zero =>
    have a (i : ℕ) (h : i < G.N) : G.slope 0 i = 1 := by
      rw [slope,G.free h,G.free h.le,x_next,add_sub_cancel_left,div_self G.hp.ne']
    refine ⟨fun i h => ?_,fun i h => ?_⟩
    · rw [a i h];exact ⟨zero_le_one,le_rfl⟩
    · rw [a i (by omega),a (i+1) h]
  | succ b H =>
    have d (i : ℕ) (hi : i < G.N) :
        0 ≤ G.slope (b+1) i ∧ G.slope (b+1) i ≤ G.slope b (G.L (i+1)) := by
      induction i with
      | zero =>
        rw [origin]
        exact ⟨le_rfl,(H.bounds _ ((G.lag 0).trans_lt hi)).1⟩
      | succ i ih =>
        have a := ih (by omega)
        have q := G.next_slope H hi a.2
        exact ⟨a.1.trans q.1,q.2⟩
    refine ⟨fun i h => ?_,fun i h => (G.next_slope H h (d i (by omega)).2).1⟩
    have u := d i h
    exact ⟨u.1,u.2.trans (H.bounds _ ((G.lag i).trans_lt h)).2⟩

end
end Prophet58.Coin.Grid
