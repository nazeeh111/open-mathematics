import Cubic.Second
import Cubic.Packing
import Cubic.NormTransport

/-!
Iterate the two-vertex saving over a plan. A plan is valid for all
values of the previously conditioned spins. Only after its last step
do we use the variable-measure theorem on the remaining graph.
-/
noncomputable section
namespace Cubic.Stability
open Edges Finset Single
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
  {E : Edges V} {w t : V} {κ σ : Price S} {η : ℝ}
  {W : Matrix S S ℝ} {μ : S → ℝ} {m : V → S → ℝ}

private theorem double_drop (h : Normal W μ) (hv : Valid E m μ) (s : Site E m μ w t) :
    part E W m = ∑ x, μ x * ∑ y, μ y * part ((E.drop w).drop t) W
      (after (E.drop w) W μ (after E W μ m w x) t y) := by
  rw [part_drop hv.simple h.symm h.prob m w,(s.first w (.inl rfl)).2.1]
  exact sum_congr rfl fun x _ => by
    rw [part_drop (hv.simple.drop w) h.symm h.prob _ t,(s.center hv W x).2]

theorem apply_plan (a : Fees κ σ W μ η)
    (hr : ProductRule (V ⊕ (V × V)) S)
    (hbase : ∀ (F : Edges V) (l : V → S → ℝ), Valid F l μ →
      part F W l ≤ η ^ F.triangles.card * bound κ F l)
    (hp : 0 ≤ rho W μ) (hv : Valid E m μ) {n : ℕ} (p : Plan W μ E m n) :
    part E W m ≤ η ^ E.triangles.card * rho W μ ^ n * bound κ E m := by
  induction p with
  | done F l =>
    rw [pow_zero,mul_one]
    exact hbase F l hv
  | @step F l n w t site _ ih =>
    let c := η ^ F.triangles.card * rho W μ ^ n
    let R := (F.drop w).drop t
    let m' (x y : S) := after (F.drop w) W μ (after F W μ l w x) t y
    have hc : 0 ≤ c := mul_nonneg (pow_nonneg a.single.discount _) (pow_nonneg hp _)
    have nt : ¬ (F.drop w).Tri t :=
      fun h => (site.second t (.inl rfl)).2.2 (h.mono (drop_sub _ _))
    have hτ : F.triangles.card = R.triangles.card :=
      (no_loss_triangles hv.simple (site.first w (.inl rfl)).2.2).trans
        (no_loss_triangles (hv.simple.drop w) nt)
    have hclear : (F.drop w).Clear t := by
      intro v ha htri
      apply (site.second v (.inr (.inl (adj_drop.mp ha).1))).2.2
      exact htri.mono (PairStep.residual_sub _ _ _)
    have hi (x y : S) : part R W (m' x y) ≤ c * bound κ R (m' x y) := by
      unfold c
      rw [hτ]
      exact ih x y (after_valid a.normal (site.valid a.normal hv x) hclear y)
    calc
      _ = ∑ x, μ x * ∑ y, μ y * part R W (m' x y) := double_drop a.normal hv site
      _ ≤ ∑ x, μ x * ∑ y, μ y * (c * bound κ R (m' x y)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hi x y) (a.normal.mass y))
          (a.normal.mass x)
      _ = c * (∑ x, μ x * ∑ y, μ y * bound κ R (m' x y)) := by
        simp only [mul_left_comm (μ _) c, ← mul_sum]
      _ ≤ c * (rho W μ * bound κ F l) :=
        mul_le_mul_of_nonneg_left (site.average a hr hv) hc
      _ = _ := by unfold c; rw [pow_succ (rho W μ)]; ring

/-- A fixed discount per vertex outside complete bipartite components. -/
noncomputable def delta (η ρ : ℝ) := max (η ^ (1 / 138 : ℝ)) (ρ ^ (1 / 188 : ℝ))

theorem delta_range {ρ : ℝ} (hη : 0 < η) (hη' : η < 1) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    0 < delta η ρ ∧ delta η ρ < 1 := by
  unfold delta
  exact ⟨(Real.rpow_pos_of_pos hη _).trans_le (le_max_left _ _),
    max_lt (Real.rpow_lt_one hη.le hη' (by norm_num))
      (Real.rpow_lt_one hρ.le hρ' (by norm_num))⟩

theorem combine {ρ : ℝ} (hη : 0 < η) (hη' : η < 1) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {u τ n : ℕ} (hu : u ≤ 138 * τ + 188 * n) :
    η ^ τ * ρ ^ n ≤ delta η ρ ^ u := by
  obtain ⟨hd,hd'⟩ := delta_range hη hη' hρ hρ'
  have he : η ≤ delta η ρ ^ 138 := by
    have eq : (η ^ (1 / 138 : ℝ)) ^ 138 = η := by
      rw [one_div]
      exact Real.rpow_inv_natCast_pow hη.le (by decide : (138 : ℕ) ≠ 0)
    exact eq.symm.trans_le (pow_le_pow_left₀
      (Real.rpow_pos_of_pos hη _).le (le_max_left _ _) _)
  have hr : ρ ≤ delta η ρ ^ 188 := by
    have eq : (ρ ^ (1 / 188 : ℝ)) ^ 188 = ρ := by
      rw [one_div]
      exact Real.rpow_inv_natCast_pow hρ.le (by decide : (188 : ℕ) ≠ 0)
    exact eq.symm.trans_le (pow_le_pow_left₀
      (Real.rpow_pos_of_pos hρ _).le (le_max_right _ _) _)
  apply le_trans _ (pow_le_pow_of_le_one hd.le hd'.le hu)
  rw [pow_add,pow_mul,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ hη.le he _) (pow_le_pow_left₀ hρ.le hr _)
    (pow_nonneg hρ.le _) (pow_nonneg (pow_nonneg hd.le _) _)

theorem weighted_stability (a : Fees κ σ W μ η) (hη : 0 < η) (hη' : η < 1)
    (hv : Varies W μ) (hr : ProductRule (V ⊕ (V × V)) S)
    (hbase : ∀ (F : Edges V) (l : V → S → ℝ), Valid F l μ →
      part F W l ≤ η ^ F.triangles.card * bound κ F l)
    (he : E.Simple) (h3 : E.CubicGraph) :
    (part E W (fun _ => μ)) ^ 6 ≤
      (delta η (rho W μ) ^ outsideCount E) ^ 6 * K W μ ^ Fintype.card V := by
  have h : Valid E (fun _ => μ) μ :=
    ⟨he,fun v => (h3 v).le,fun _ => a.normal.mass,fun v _ => ⟨h3 v,rfl⟩⟩
  obtain ⟨hn,hl⟩ := rho_bounds a.normal a.pos hv
  obtain ⟨n,p,hcount⟩ := packing he h3 W μ
  apply cubic_of_bound a.normal he h3 a.base
  apply (apply_plan a hr hbase hn.le h p).trans
  apply mul_le_mul_of_nonneg_right (combine hη hη' hn hl hcount)
  have hdeg (v : V) : E.deg v = 3 := h3 v
  simp only [bound,isoFee,edgeFee,hdeg,show (3 : ℕ) ≠ 0 by decide,if_false,
    prod_const_one,one_mul,prod_const]
  exact pow_nonneg (a.price.nn a.normal.mass a.normal.mass 3 3) _

end Cubic.Stability
