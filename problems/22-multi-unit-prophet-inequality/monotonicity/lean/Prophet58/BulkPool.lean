import Prophet58.BulkBalance
import Prophet58.Calibrated
import Prophet58.Pricing

/-! Use only two moments of the actual pooled labels to pay for
departures of the conditional success probability from its reference. -/
namespace Prophet58.Bulk
noncomputable section
open Threshold

def shifted (a s x : ℝ) := (x-a+s)^2
def bill (a h s x : ℝ) := (5*h^2/(2*s))*shifted a s x

theorem second (k m : ℕ) :
    ((k:ℝ)+m+3+1)*aggregate k m (fun x => x^2) = (k+1:ℝ)*(k+2:ℝ) := by
  have f : (fun x => Beta.dens k (m+1) x*x^2) = Beta.dens (k+2) (m+1) := by
    funext x
    unfold Beta.dens
    rw [pow_add x k 2]
    ring
  have n := Beta.normalized (k+2) (m+1)
  have l := Beta.left_coeff k (m+1)
  have b := Beta.left_coeff (k+1) (m+1)
  rw [Nat.cast_succ,show (k:ℝ)+(m+1)+2=k+m+3 by ring] at l
  rw [Nat.cast_succ,Nat.cast_succ,show (k:ℝ)+1+(m+1)+2=k+m+3+1 by ring,
    show (k:ℝ)+1+1=k+2 by ring] at b
  rw [aggregate,f,← mul_assoc ((k:ℝ)+m+3),← l]
  change _ * (_ * _ * Beta.mass _ _) = _
  rw [show ((k:ℝ)+m+3+1)*(Beta.norm (k+1) (m+1)*((k:ℝ)+1)*Beta.mass (k+2) (m+1)) =
      (((k:ℝ)+m+3+1)*Beta.norm (k+1) (m+1))*Beta.mass (k+2) (m+1)*((k:ℝ)+1) by ring,
    ← b]
  linear_combination ((k:ℝ)+1)*((k:ℝ)+2)*n

theorem shift_formula (k m : ℕ) (a s : ℝ) :
    aggregate k m (shifted a s) =
    aggregate k m (fun x => x^2)+2*(s-a)*(k+1:ℝ)+(s-a)^2*((k:ℝ)+m+3) := by
  have e : shifted a s = (fun x : ℝ => x^2) + (2*(s-a)) • (fun x => x) +
      (fun _ => (s-a)^2) := by
    ext x
    simp only [shifted,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have cf : Continuous (fun x : ℝ => x^2) := by fun_prop
  have cg : Continuous ((2*(s-a)) • (fun x : ℝ => x)) := by
    change Continuous (fun x : ℝ => (2*(s-a))*x)
    fun_prop
  rw [← supplied,e,supply_add k (m+1)
    (f := (fun x : ℝ => x^2) + (2*(s-a)) • (fun x => x))
    (g := fun _ => (s-a)^2) (cf.add cg) continuous_const,
    supply_add _ _ cf cg,supply_mul,supply_const,supplied,supplied,
    aggregate_id,Nat.cast_succ]
  ring

theorem variance {N K a q s : ℝ} (hn : 0 < N) (ha : 0 < a) (hb : a < 1)
    (hk : N*a=K) (hq : (N+1)*q=K*(K+1)) (hs : N*s^2=a*(1-a)) :
    q+2*(s-a)*K+(s-a)^2*N ≤ 2*(a*(1-a)) := by
  subst K
  have e := mul_nonneg ha.le (sub_nonneg.mpr hb.le)
  have u : q ≤ N*a^2+a*(1-a) := by
    apply le_of_mul_le_mul_left _ (show 0 < N+1 by positivity)
    linarith only [hq,e]
  linarith only [hs,u]

variable {a s h : ℝ}

theorem unit_cover (a h : ℝ) (hs : 0 < s) (x : ℝ) :
    charge a h x ≤ bill a h s x := by
  have q : 4*s*max 0 (x-a) ≤ (x-a+s)^2 := by
    rcases le_total (x-a) 0 with l|l
    · rw [max_eq_left l,mul_zero]
      exact sq_nonneg _
    rw [max_eq_right l]
    linarith only [sq_nonneg (x-a-s)]
  rw [charge,bill,shifted,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg h)]

theorem tariff (a h p : ℝ) (hs : 0 < s) :
    Tariff p (charge a h) (bill a h s) 0 0 where
  allowance := le_rfl
  continuous := by unfold bill shifted; fun_prop
  convex := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ u v hu hv e
    simp only [smul_eq_mul,bill,shifted]
    rw [show v=1-u by linarith only [e]]
    have q := mul_nonneg (mul_nonneg hu (show 0 ≤ 1-u by linarith only [e,hv])) (sq_nonneg (x-y))
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ 5*h^2/(2*s) by positivity)]
  interior := by
    intro x _ _
    rw [zero_mul,add_zero]
    exact unit_cover a h hs x
  forced := by
    intro x _ _
    rw [zero_mul,bill,shifted]
    positivity

theorem integral_charge (k m : ℕ) (ha : 0 < a) (hb : a < 1) (hh : 0 < h)
    (hk : ((k:ℝ)+m+3)*a=k+1)
    (he : ((k:ℝ)+m+3)*h^2*(a*(1-a)) = 1) :
    aggregate k m (bill a h (a*(1-a)*h)) ≤ 5*h := by
  let s := a*(1-a)*h
  have p := sub_pos.mpr hb
  have ps : 0 < s := by unfold s;positivity
  have es : ((k:ℝ)+m+3)*s^2 = a*(1-a) := by
    unfold s
    linear_combination (a*(1-a))*he
  have t : aggregate k m (shifted a s) ≤ 2*(a*(1-a)) := by
    rw [shift_formula]
    exact variance (by positivity) ha hb hk (by rw [second]; ring) es
  have g := mul_le_mul_of_nonneg_left t (show 0 ≤ 5*h^2/(2*s) by positivity)
  change aggregate k m ((5*h^2/(2*s)) • shifted a s) ≤ 5*h
  rw [← supplied,supply_mul,supplied]
  refine g.trans_eq ?_
  unfold s
  field_simp
  ring

theorem positive_deficit {M cap y : ℝ} {b : ℕ} {T : Tree} {f : ℝ → ℝ}
    (v : Valid M cap f b y T) : 0 ≤ deficit T := by
  induction v with
  | full => exact le_rfl
  | forced _ _ c _ => exact c
  | step _ _ hp _ hu _ _ _ _ i j =>
    exact add_nonneg (mul_nonneg hp.le i) (mul_nonneg (sub_nonneg.mpr hu.le) j)

theorem pooled {k m : ℕ} (C : Calibration k m) (ha : 0 < a) (hb : a < 1) (hh : 0 < h)
    (hk : ((k:ℝ)+m+3)*a=k+1)
    (he : ((k:ℝ)+m+3)*h^2*(a*(1-a)) = 1) :
    sumFee (charge a h) C.t ≤ 5*h := by
  have v := positive_deficit C.valid
  rw [C.exact_deficit] at v
  have u : val (k+1) (k+m+3) ≤ 1 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right v (by positivity : (0:ℝ) < k+1))
  have l : 0 ≤ val (k+1) (k+m+3) :=
    val_lower (fun L => div_nonneg (online_nonnegative _ _ _) (L.positive.le.trans (prophet_min L _ _)))
  have b := sub_pos.mpr hb
  have s := Prophet58.charge (tariff a h C.p
    (show 0 < a*(1-a)*h by positivity)) C.pool C.prices
  rw [zero_mul,zero_mul,add_zero,add_zero] at s
  exact s.trans ((mul_le_mul_of_nonneg_left (integral_charge k m ha hb hh hk he) l).trans
    (mul_le_of_le_one_left (by positivity) u))

end
end Prophet58.Bulk
