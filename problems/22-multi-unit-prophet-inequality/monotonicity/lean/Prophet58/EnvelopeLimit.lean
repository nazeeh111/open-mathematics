import Prophet58.EnvelopeLaw

/-! The first variation of the prophet value of the symmetric three-point law. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Threshold Filter Topology Set

namespace Mass

variable (d : Mass)

def lift (x : ℝ) := (d.curve x - x)/d.c

theorem lift_cont : Continuous d.lift :=
  (d.curve_cont.sub (continuous_id' : Continuous (fun x : ℝ => x))).div_const _

theorem lift_bound {x : ℝ} (hx : x ∈ unit) : |d.lift x| ≤ 1 := by
  have u : d.curve x - x ≤ d.c := by
    unfold curve
    linarith only [min_le_left x (1-d.c),min_le_right x d.c]
  have t : 0 ≤ d.curve x - x := by
    unfold curve
    rcases le_total x (1-d.c) with h|h
    · rw [min_eq_left h,add_sub_cancel_left]
      exact le_min hx.1 d.pos.le
    rw [min_eq_right h,min_eq_right (d.small.le.trans h)]
    linarith only [hx.2]
  rw [lift,abs_of_nonneg (div_nonneg t d.pos.le),div_le_iff₀ d.pos,one_mul]
  exact u

theorem lift_decompose :
    d.curve = (fun x => x)+d.c • d.lift := by
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,lift,
    mul_div_cancel₀ _ d.pos.ne']
  ring

theorem partition (k m : ℕ) :
    prophet d.law (k+m+2) (k+1) = (k:ℝ)+1+d.c*supply k m d.lift := by
  rw [← d.exact_supply,d.lift_decompose,
    supply_add k m (f:=fun x => x) (g:=d.c • d.lift)
      (by fun_prop) (by simp only [Pi.smul_def,smul_eq_mul]; exact continuous_const.mul d.lift_cont),
    linear,supply_mul]

end Mass

def symmetric (i : ℕ) : Mass where
  c := (1/((i:ℝ)+1))/4
  pos := by positivity
  small := by
    have h : 1/((i:ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [Nat.cast_nonneg (α:=ℝ) i]
    linarith only [h]

theorem radii : Tendsto (fun i => (symmetric i).c) atTop (𝓝 0) := by
  simpa only [symmetric,zero_div] using
    tendsto_one_div_add_atTop_nhds_zero_nat.div_const (4:ℝ)

theorem eventually_one {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun i => (symmetric i).lift x) atTop (𝓝 1) := by
  apply Tendsto.congr' _ (tendsto_const_nhds (x:=(1:ℝ)))
  filter_upwards [radii.eventually (gt_mem_nhds hx.1),
    radii.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with i hi hj
  have h : x ≤ 1-(symmetric i).c := by
    change (symmetric i).c < 1-x at hj
    linarith only [hj]
  rw [Mass.lift,Mass.curve,min_eq_left h,min_eq_right hi.le,add_sub_cancel_left,
    div_self (symmetric i).pos.ne']

theorem approaches (k m : ℕ) :
    Tendsto (fun i => supply k m (symmetric i).lift) atTop (𝓝 ((k:ℝ)+m+2)) := by
  rw [← unit_mass k m]
  exact supply_limit k m (B:=1) (fun i => (symmetric i).lift_cont)
    (fun i _ hx => (symmetric i).lift_bound hx) (fun _ hx => eventually_one hx)

theorem near (k m : ℕ) {gap δ : ℝ} (hg : 0 < gap) (hd : 0 < δ) :
    ∃ d : Mass, d.c < δ ∧
      (k:ℝ)+1+d.c*((k:ℝ)+m+2-gap) < prophet d.law (k+m+2) (k+1) := by
  obtain ⟨i,hc,h⟩ := ((radii.eventually (gt_mem_nhds hd)).and
    ((approaches k m).eventually (lt_mem_nhds (sub_lt_self _ hg)))).exists
  refine ⟨symmetric i,hc,?_⟩
  rw [Mass.partition]
  exact add_lt_add_left (mul_lt_mul_of_pos_left h (symmetric i).pos) _

end
end Prophet58.CurveTransfer
