import Prophet58.BulkSpline

/-! The mass of the fully active quadratic summands gives a lower
bound on the Jensen gap. The remaining summands are convex even
when a segment crosses a knot. -/
namespace Prophet58.Bulk
noncomputable section

def center (u v : ℝ) := max 0 (max u (-v))
def score (l : List Weight) (x : ℝ) := 2/5-loss l |2*x-1|

variable {p u v x y a : ℝ} {i : ℕ} {l : List Weight}

theorem mix_const (p a : ℝ) : mix p a a = a := by unfold mix; ring

theorem mix_square (p u v : ℝ) :
    mix p (u^2) (v^2) = (mix p u v)^2+p*(1-p)*(v-u)^2 := by
  unfold mix
  ring

theorem convex_cut (hp : 0 ≤ p) (hb : p ≤ 1) (a u v : ℝ) :
    cut a |mix p u v| ^ 2 ≤ mix p (cut a |u| ^ 2) (cut a |v| ^ 2) := by
  have b := sub_nonneg.mpr hb
  have e : cut a |mix p u v| ≤ mix p (cut a |u|) (cut a |v|) := by
    refine max_le (add_nonneg (mul_nonneg hp (cut_nn _ _))
      (mul_nonneg b (cut_nn _ _))) ?_
    have c := mix_mono hp hb (show |u|-a ≤ cut a |u| from le_max_right _ _)
      (show |v|-a ≤ cut a |v| from le_max_right _ _)
    have h : |mix p u v| ≤ mix p |u| |v| := by
      unfold mix
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg b]
    unfold mix at *
    linarith only [c,h]
  rw [mix_square]
  exact (pow_le_pow_left₀ (cut_nn _ _) e 2).trans
    (le_add_of_nonneg_right (by positivity))

theorem mix_between (hp : 0 ≤ p) (hb : p ≤ 1) (h : u ≤ v) :
    u ≤ mix p u v ∧ mix p u v ≤ v := by
  have s := mix_mono hp hb (le_refl u) h
  have t := mix_mono hp hb h (le_refl v)
  rw [mix_const p u] at s
  rw [mix_const p v] at t
  exact ⟨s,t⟩

theorem exact_cut (hp : 0 ≤ p) (hb : p ≤ 1)
    (h : u ≤ v) (ha : 0 ≤ a) (hc : a ≤ center u v) :
    mix p (cut a |u| ^ 2) (cut a |v| ^ 2) - cut a |mix p u v| ^ 2 =
      p*(1-p)*(v-u)^2 := by
  have k := mix_between hp hb h
  unfold center at hc
  rcases le_max_iff.mp hc with h0|r
  · have z (x : ℝ) : cut a |x| ^ 2 = x^2 := by
      rw [cut,le_antisymm h0 ha,sub_zero,max_eq_right (abs_nonneg _),sq_abs]
    rw [z,z,z,mix_square]
    ring
  rcases le_max_iff.mp r with hu|hv
  · have z (x : ℝ) (hx : u ≤ x) : cut a |x| = x-a := by
      rw [cut,abs_of_nonneg (ha.trans (hu.trans hx)),max_eq_right (sub_nonneg.mpr (hu.trans hx))]
    rw [z u le_rfl,z v h,z _ k.1]
    unfold mix
    ring
  have z (x : ℝ) (hx : x ≤ v) : cut a |x| = -x-a := by
    have w := hv.trans (neg_le_neg hx)
    rw [cut,abs_of_nonpos (by linarith only [ha,w]),max_eq_right (sub_nonneg.mpr w)]
  rw [z u h,z v le_rfl,z _ k.2]
  unfold mix
  ring

theorem sum_gap (hp : 0 ≤ p) (hb : p ≤ 1)
    (huv : u ≤ v) (hi : node i ≤ center u v) (l : List Weight) :
    coeff l i * (p*(1-p)*(v-u)^2) ≤
      mix p (loss l |u|) (loss l |v|) - loss l |mix p u v| := by
  induction l with
  | nil => simp [coeff,active,loss,mix]
  | cons w l ih =>
    rw [loss,loss,loss,coeff,active,Nat.cast_add,add_div]
    unfold coeff at ih
    by_cases h : w.index ≤ i
    · rw [if_pos h]
      have ha : node w.index ≤ center u v :=
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) width_pos.le).trans hi
      have b := congrArg (fun t => mass w*t) (exact_cut hp hb huv (node_nn _) ha)
      unfold mass mix at *
      linarith only [b,ih]
    rw [if_neg h,Nat.cast_zero,zero_div,zero_add]
    have b := mul_le_mul_of_nonneg_left (convex_cut hp hb (node w.index) u v) (mass_nn w)
    unfold mix at *
    linarith only [b,ih]

theorem center_bounds (h : u ≤ v) :
    0 ≤ center u v ∧ center u v ≤ |u| ∧ center u v ≤ |v| ∧
    |u|-center u v ≤ v-u ∧ |v|-center u v ≤ v-u := by
  have s : center u v ≤ |u| := max_le (abs_nonneg _)
    (max_le (le_abs_self _) ((neg_le_neg h).trans (neg_le_abs _)))
  have t : center u v ≤ |v| := max_le (abs_nonneg _)
    (max_le (h.trans (le_abs_self _)) (neg_le_abs _))
  have a : u ≤ center u v := le_sup_of_le_right (le_max_left _ _)
  have b : -v ≤ center u v := le_sup_of_le_right (le_max_right _ _)
  refine ⟨le_max_left _ _,s,t,?_,?_⟩
  · rw [sub_le_iff_le_add,abs_le]
    constructor <;> linarith only [a,b,h]
  · rw [sub_le_iff_le_add,abs_le]
    constructor <;> linarith only [a,b,h]

theorem score_range (hc : check l = true) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 < score l x ∧ score l x ≤ 2/5 := by
  have a : |2*x-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨sub_pos.mpr (loss_bound hc a),sub_le_self _ (loss_nn _ _)⟩

theorem from_center (hc : check l = true) (hs : a ≤ |u|) (ht : |u| ≤ 1) :
    loss l |u| - loss l a ≤ 2*(|u|-a) :=
  (loss_change l hs ht).trans (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hs)) (max_rate hc))

theorem gap_pos (l : List Weight) (hp : 0 ≤ p) (hb : p ≤ 1) (x y : ℝ) :
    0 ≤ score l (mix p x y) - mix p (score l x) (score l y) := by
  have h (l : List Weight) :
      loss l |mix p (2*x-1) (2*y-1)| ≤ mix p (loss l |2*x-1|) (loss l |2*y-1|) := by
    induction l with
    | nil => simp [loss,mix]
    | cons w vs ih =>
      have a := mul_le_mul_of_nonneg_left (convex_cut hp hb (node w.index) (2*x-1) (2*y-1))
        (mass_nn w)
      rw [loss,loss,loss]
      unfold mix at *
      linarith only [a,ih]
  rw [score,show 2*mix p x y-1=mix p (2*x-1) (2*y-1) by unfold mix;ring,
    score,score]
  have a := h l
  unfold mix at *
  linarith only [a]

theorem quadratic (hc : check l = true) (hp : 0 ≤ p) (hb : p ≤ 1)
    (hx : 0 ≤ x) (hy : y ≤ 1) (h : x ≤ y) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 2/5 ∧ b-4*(y-x) ≤ score l x ∧ b-4*(y-x) ≤ score l y ∧
      p*(1-p)*(y-x)^2 ≤ 2*b*(score l (mix p x y)-mix p (score l x) (score l y)) := by
  let u := 2*x-1
  let v := 2*y-1
  have huv : u ≤ v := by unfold u v;linarith
  obtain ⟨hz,a,c,d,e⟩ := center_bounds huv
  have ux : |u| ≤ 1 := by unfold u;rw [abs_le];constructor <;>linarith
  have vy : |v| ≤ 1 := by unfold v;rw [abs_le];constructor <;>linarith
  have lq := a.trans ux
  obtain ⟨i,hi,b⟩ := certified_curvature hc hz lq
  refine ⟨2/5-loss l (center u v),sub_pos.mpr (loss_bound hc lq),sub_le_self _ (loss_nn _ _),
    ?_,?_,?_⟩
  · have r := from_center hc a ux
    unfold u v at *
    rw [score]
    linarith only [r,d]
  · have r := from_center hc c vy
    unfold u v at *
    rw [score]
    linarith only [r,e]
  have ag := sum_gap hp hb huv hi l
  have s := mul_le_mul_of_nonneg_right b (show 0 ≤ p*(1-p)*(y-x)^2 from
    mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hb)) (sq_nonneg _))
  have t := mul_le_mul_of_nonneg_left ag (sub_nonneg.mpr (loss_bound hc lq).le)
  rw [score,show 2*mix p x y-1=mix p u v by unfold mix u v;ring,score,score]
  rw [show v-u=2*(y-x) by unfold u v;ring] at t
  unfold mix at t ⊢
  change _ ≤ 2*(2/5-loss l (center u v))*
    ((2/5-loss l |p*u+(1-p)*v|)-(p*(2/5-loss l |u|)+(1-p)*(2/5-loss l |v|)))
  linarith only [s,t]

end
end Prophet58.Bulk
