import Prophet58.CoinSlopes

/-! A line on one cell is below the interpolated premium everywhere. -/
namespace Prophet58.Coin.Grid
noncomputable section

variable {m : ℕ} (G : Grid m) {b i j : ℕ} {y : ℝ}

def affine (b i : ℕ) (y : ℝ) := G.premium b i+(y-G.x i)*G.slope b i

theorem at_left (b i : ℕ) : G.affine b i (G.x i) = G.premium b i := by simp [affine]

theorem at_right (b i : ℕ) : G.affine b i (G.x (i+1)) = G.premium b (i+1) := by
  rw [affine,x_next,add_sub_cancel_left,rise]
  ring

theorem place (h : 0 ≤ y) (u : y ≤ m+2) :
    ∃ i, i < G.N ∧ G.x i ≤ y ∧ y ≤ G.x (i+1) := by
  suffices a : ∀ n : ℕ, 0 < n → y ≤ G.x n →
      ∃ i, i < n ∧ G.x i ≤ y ∧ y ≤ G.x (i+1) from
    a G.N G.first (by rw [x_top];exact u)
  intro n
  induction n with
  | zero => intro k;omega
  | succ n ih =>
    intro _ a
    rcases le_total (G.x n) y with v|v
    · exact ⟨n,Nat.lt_succ_self _,v,a⟩
    rcases Nat.eq_zero_or_pos n with e|e
    · subst n;exact ⟨0,by omega,by rw [x_zero];exact h,a⟩
    · obtain ⟨i,l,t,w⟩ := ih e v
      exact ⟨i,by omega,t,w⟩

theorem slope_inc (b : ℕ) (e : i ≤ j) (h : j < G.N) :
    G.slope b i ≤ G.slope b j := by
  induction j,e using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans ((G.curve b).ordered _ h)

theorem lower_right (b : ℕ) (e : i ≤ j) (h : j ≤ G.N) :
    G.affine b i (G.x j) ≤ G.premium b j := by
  induction j,e using Nat.le_induction with
  | base => exact (G.at_left b i).le
  | succ j ij ih =>
    have f := ih (by omega)
    have d := mul_le_mul_of_nonneg_left (G.slope_inc b ij h) G.hp.le
    rw [G.rise b j] at d
    unfold affine at f ⊢
    rw [x_next]
    linarith only [f,d]

theorem lower_left (b : ℕ) (e : j ≤ i) (h : i < G.N) :
    G.affine b i (G.x j) ≤ G.premium b j := by
  have v (k : ℕ) (a : j ≤ k) (q : k ≤ i) :
      G.premium b k-G.premium b j ≤ (G.x k-G.x j)*G.slope b i := by
    induction k,a using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have f := ih (by omega)
      have d := mul_le_mul_of_nonneg_left (G.slope_inc b (by omega : k ≤ i) h) G.hp.le
      rw [rise] at d
      rw [x_next]
      linarith only [f,d]
  unfold affine
  linarith only [v i e le_rfl]

theorem below (b : ℕ) (hi : i < G.N) (hj : j ≤ G.N) :
    G.affine b i (G.x j) ≤ G.premium b j := by
  rcases le_total i j with e|e
  · exact G.lower_right b e hj
  · exact G.lower_left b e hi

theorem dominate (b : ℕ) (hi : i < G.N) (hj : j < G.N)
    (l : G.x j ≤ y) (u : y ≤ G.x (j+1)) :
    G.affine b i y ≤ G.affine b j y := by
  rcases le_total (G.slope b i) (G.slope b j) with e | e
  · have v := G.below b hi hj.le
    unfold affine at v ⊢
    linarith only [v,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr e)]
  · have a := G.below b hi hj
    have v := G.at_right b j
    unfold affine at v a ⊢
    linarith only [a,v,mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr e)]

theorem nonnegative (b : ℕ) (hi : i < G.N)
    (l : G.x i ≤ y) (u : y ≤ G.x (i+1)) : 0 ≤ G.affine b i y := by
  have v := G.dominate b G.first hi l u
  have h := mul_nonneg ((G.x_pos i).trans l) ((G.curve b).bounds 0 G.first).1
  exact le_trans (by rw [affine,initial,x_zero,sub_zero,zero_add]; exact h) v

theorem first_line (hi : i < G.N) (y : ℝ) : G.affine 0 i y = y := by
  rw [affine,slope,G.free hi,G.free hi.le,x_next,add_sub_cancel_left,div_self G.hp.ne']
  ring

end
end Prophet58.Coin.Grid
