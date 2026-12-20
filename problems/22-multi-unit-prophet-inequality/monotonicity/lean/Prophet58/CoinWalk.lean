import Prophet58.CoinLines
import Prophet58.Calibrated

/-! A path-independent error bound. A rejected position can be
charged one mesh length. Selection and clipping are free. -/
namespace Prophet58.Coin.Grid
noncomputable section

variable {m : ℕ} (G : Grid m) {b i j l : ℕ} {p w y : ℝ}

theorem mesh_error (hi : i < G.N) (h : G.x i ≤ w) (u : w ≤ G.x (i+1)) :
    -(G.δ) ≤ feedback m w-G.x (G.L (i+1)) ∧
    feedback m w-G.x (G.L (i+1)) ≤ G.δ := by
  obtain ⟨v,t⟩ := feedback_order ((G.x_pos i).trans h) u (G.x_bound hi)
  have a : G.x (G.L (i+1)) ≤ feedback m (G.x (i+1)) := G.lower _ hi
  have c : feedback m (G.x (i+1)) ≤ G.x (G.L (i+1))+G.δ := G.upper _ hi
  constructor <;> linarith only [a,c,v,t,h,G.x_next i]

theorem premium_step (b : ℕ) (hi : i < G.N) (hj : j < G.N)
    (h : G.x i ≤ w) (u : w ≤ G.x (i+1)) :
    G.affine b j (feedback m w) ≤ G.affine (b+1) i w +
      (1+feedback m w-w)*G.slope (b+1) i + G.δ := by
  have below := G.below b hj ((G.lag i).trans hi.le)
  obtain ⟨a,c⟩ := G.mesh_error hi h u
  obtain ⟨s,t⟩ := (G.curve b).bounds _ hj
  obtain ⟨v,q⟩ := (G.curve (b+1)).bounds _ hi
  have d : (feedback m w - G.x (G.L (i+1))) *
      (G.slope b j-G.slope (b+1) i) ≤ G.δ := by
    rcases le_total (G.slope b j) (G.slope (b+1) i) with e|e
    · have g := mul_le_mul_of_nonpos_right a (sub_nonpos.mpr e)
      linarith only [g,mul_le_mul_of_nonneg_left
        (show G.slope (b+1) i - G.slope b j ≤ 1 by linarith only [q,s]) G.hp.le]
    · have g := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr e)
      linarith only [g,mul_le_mul_of_nonneg_left
        (show G.slope b j - G.slope (b+1) i ≤ 1 by linarith only [t,v]) G.hp.le]
  have H := G.line hi b
  unfold width at H
  unfold affine at below ⊢
  linarith only [below,d,H]

theorem action (b : ℕ) (hi : i < G.N) (hj : j < G.N) (hl : l < G.N)
    (h : G.x i ≤ w) (u : w ≤ G.x (i+1))
    (a : G.x l ≤ y) (c : y ≤ G.x (l+1))
    (e : y=req p w (feedback m w)) (hp : p ≤ 1) :
    mix p (G.affine (b+1) i w + ((b:ℝ)+1)*G.δ)
      (G.affine b j (feedback m w) + b*G.δ) ≤
    G.affine (b+1) l y + ((b:ℝ)+1)*G.δ := by
  have R := mul_le_mul_of_nonneg_left (G.premium_step b hi hj h u)
    (sub_nonneg.mpr hp)
  have H : G.affine (b+1) i y = G.affine (b+1) i w +
      (1-p)*(1+feedback m w-w)*G.slope (b+1) i := by
    rw [e,req_left,affine,affine]; ring
  have D := G.dominate (b+1) hi hl a c
  unfold mix
  linarith only [R,H,D]

theorem walk {cap : ℝ} {T : Tree} (v : Valid (m+2) cap (feedback m) b y T)
    (hl : l < G.N) (a : G.x l ≤ y) (c : y ≤ G.x (l+1)) :
    cost y T ≤ G.affine b l y + b*G.δ := by
  induction v generalizing l with
  | @full b y _ _ _ _ =>
    rw [cost]
    exact add_nonneg (G.nonnegative _ hl a c) (mul_nonneg (Nat.cast_nonneg _) G.hp.le)
  | forced =>
    rw [cost,G.first_line hl,Nat.cast_zero,zero_mul,add_zero]
  | @step b y p w s r _ _ hp _ hu _ rule vl vr il ir =>
    rw [cost,Nat.cast_succ]
    rcases rule with e | ⟨_,z,t⟩
    · obtain ⟨i,hi,li,ui⟩ := G.place vl.range.1 vl.range.2
      obtain ⟨j,hj,lj,uj⟩ := G.place vr.range.1 vr.range.2
      have h := mix_mono hp.le hu.le (il hi li ui) (ir hj lj uj)
      rw [Nat.cast_succ] at h
      exact h.trans (G.action b hi hj hl li ui a c e hu.le)
    · simp only [zero_cost vl z,zero_cost vr t,mix,mul_zero,add_zero]
      exact add_nonneg (G.nonnegative _ hl a c) (mul_nonneg (by positivity) G.hp.le)

theorem end_bound {cap : ℝ} {T : Tree}
    (v : Valid (m+2) cap (feedback m) (m+2) (m+2) T) :
    cost (m+2) T ≤ G.premium (m+2) G.N + ((m:ℝ)+2)*G.δ := by
  have h := G.first
  have e : G.N-1+1=G.N := by omega
  have d : G.x (G.N-1) ≤ m+2 := G.x_bound (by omega)
  have t : (m:ℝ)+2 = G.x (G.N-1+1) := by rw [e,x_top]
  have w := G.walk v (show G.N-1 < G.N by omega) d t.le
  rw [show G.affine (m+2) (G.N-1) (m+2) = G.premium (m+2) G.N by
    rw [t,G.at_right,e], Nat.cast_add,Nat.cast_ofNat] at w
  exact w

end
end Prophet58.Coin.Grid
