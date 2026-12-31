import Comparison.Restrict
import Comparison.Money

/-! A single path gives an interval of horizons. Its supporting lines
and the number of decisions are not recomputed inside the interval. -/
namespace Prophet58.Support.Route
open Channel Segment Affine
set_option maxRecDepth 5600
set_option maxHeartbeats 2400000

def covers (a : Angle) (q : Quote) (k l B H u ν s : ℕ) : Bool :=
  a.valid && a.band.shape u &&
  allow (k+1) B q.dlo q.dhi q.loss &&
  bill (k+1) B a.low.deg ν q.fee &&
  decide (0 < H ∧ H ≤ a.tail*S ∧ 18 ≤ B ∧ a.low.deg+1 ≤ B ∧
    a.low.mu*(l+2)^a.low.deg ≤ ν*B^a.low.deg ∧
    S^2*(k+1) ≤ q.rate*S*(k+1) + q.loss*q.dlo ∧
    s ≤ q.loss ∧
    (q.height*S + q.rate*q.fee)*a.band.R*S ≤ H*q.dlo*(q.loss-s))

noncomputable section
variable {k m l j H u s ν μ B Y : ℕ} {a : Angle} {q : Quote} {ps : List Segment}
    {d D X E A P F V R L Z : ℝ}

theorem adjust (y : μ*(l+2)^j ≤ ν*B^j) (p : 0 < B) (o : B ≤ m+2) :
    weight μ * (((l:ℝ)+2)/(m+2))^j ≤ weight ν := by
  have bp : 0 < (B:ℝ) := Nat.cast_pos.mpr p
  have bm : (B:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast o
  have g : weight μ * (((l:ℝ)+2)/B)^j ≤ weight ν := by
    rw [weight,weight,div_pow,div_mul_div_comm,
      div_le_div_iff₀ (mul_pos unit_pos (pow_pos bp _)) unit_pos]
    rw [mul_comm (priceUnit:ℝ),← mul_assoc (ν:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast y) unit_pos.le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) bp bm) _) (weight_nn μ)).trans g

theorem raw_price (z : (q.height*S+q.rate*q.fee)*Y*S ≤ H*q.dlo*(q.loss-s))
    (sm : s ≤ q.loss) (e : 1/d ≤ (s:ℝ)/S) :
    Y*((q.height:ℝ)/S + q.rate/(S:ℝ)*(q.fee/S)) ≤
      H/(S:ℝ) * (q.dlo/(S:ℝ)) * (q.loss/(S:ℝ)-1/d) := by
  have g := (Nat.cast_le (α:=ℝ)).mpr z
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub sm] at g
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left e _)
    (by positivity : (0:ℝ) ≤ H/(S:ℝ)*(q.dlo/(S:ℝ))))
  have sp := S_pos
  field_simp
  simp only [mul_assoc]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith only [g]

theorem settle (h : V ≤ R*X) (w : 0 ≤ A*P)
    (z : Z ≤ E) (b : A*P ≤ R*F) (e : 0 ≤ E)
    (t : R*(X+E*F) ≤ L*D*(Y/(S:ℝ)-1/d)) :
    V+A*(Z*P) ≤ L*D*(Y/(S:ℝ)-1/d) := by
  rw [mul_left_comm A]
  apply (add_le_add h ((mul_le_mul_of_nonneg_right z w).trans
    (mul_le_mul_of_nonneg_left b e))).trans
  linarith only [t]

theorem interval (h : covers a q k l B H u ν s = true)
    (r : run k l H q.height a 0 u ps = true)
    (e : 1/d ≤ (s:ℝ)/S) (lo : B ≤ m+2) (hi : m ≤ l) :
    Quote.Paid d k m := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨av,au⟩,az⟩,ab⟩,hp,ht,bp,hj,y,rate,sm,z⟩ := h
  have b := Angle.good av
  have grid : Grid a H := ⟨div_pos (Nat.cast_pos.mpr hp) S_pos,
    (div_le_iff₀ S_pos).mpr (by exact_mod_cast ht),b.forLow,b.grid,b.radius⟩
  obtain ⟨W,t,g⟩ := bound grid au r
  have rs := (Band.scale_pos b.grid).le
  have boost : a.low.amount a.band * (((l:ℝ)+2)/(m+2))^a.low.deg ≤
      a.band.scaleX * weight ν := by
    unfold Tariffs.amount
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (adjust y (by omega) lo) rs
  have c := t.restrict hi boost
  refine ⟨a.low.deg,_,_,W,by omega,c,?_⟩
  have kp : (5:ℝ) ≤ k+1 := by
    have w := az
    simp only [allow,decide_eq_true_eq] at w
    exact_mod_cast w.1
  have ku : (k:ℝ)+1 ≤ (k+1:ℕ) := by simp
  have ml : (B:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast lo
  have cash := (allow_estimate az kp ku ml).trans (Quote.rate_bound (Nat.succ_pos k) rate)
  have ch := bill_scaled (Nat.succ_pos k) (le_refl (k+1)) hj lo ab rs
  obtain ⟨j₀,j₁⟩ := allow_bounds az kp ku ml
  have dl : (q.dlo:ℝ)/S ≤ Affine.size (k+1) (m+2) := by
    rw [← div_div,Nat.cast_succ] at j₁
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < (k:ℝ)+1)).mp j₁
  have pos : 0 ≤ factor (k+1) (m+2) (a.band.scaleX * weight ν) a.low.deg *
      moment k m a.low.deg := by
    have w := c.free
    exact mul_nonneg (by unfold factor; positivity) (moment_positive k m _).le
  have z0 := raw_price z sm e
  have r0 : 0 ≤ q.loss/(S:ℝ)-1/d := sub_nonneg.mpr
    (e.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr sm) S_pos.le))
  have tail := mul_le_mul_of_nonneg_right z0 U_pos.le
  have root := (t.center hi).trans g
  have endgame : a.band.scaleX*(q.height/(S:ℝ)+q.rate/(S:ℝ)*(q.fee/S)) ≤
      (H/(S:ℝ)*U)*(q.dlo/(S:ℝ))*(q.loss/(S:ℝ)-1/d) := by
    unfold Band.scaleX
    linarith only [tail]
  have v := settle root pos cash ch (by positivity) endgame
  rw [show Prophet58.scale k m = Affine.size (k+1) (m+2) by
    unfold Prophet58.scale Affine.size
    rw [show (k:ℝ)+m+3=(k+1:ℝ)+(m+2:ℝ) by ring]]
  change _ ≤ H/(S:ℝ)*U*(Affine.size (k+1) (m+2) * Moment.target
    (Affine.size (k+1) (m+2)/(m+2)) (Affine.size (k+1) (m+2)/(k+1)) - Affine.size (k+1) (m+2)/d)
  rw [show Affine.size (k+1) (m+2) / d=Affine.size (k+1) (m+2)*(1/d) by ring,← mul_sub,← mul_assoc (H/(S:ℝ)*U)]
  exact v.trans (mul_le_mul (mul_le_mul_of_nonneg_left dl (by positivity))
    (sub_le_sub_right j₀ _) r0 (by have := t.scale; exact (mul_pos this (Affine.size_pos
      (by positivity) (by positivity))).le))

end
end Prophet58.Support.Route
