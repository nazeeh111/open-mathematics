import Prophet58.RegretApprox
import Prophet58.VirtualTest

/-! Every feasible virtual tree gives a simultaneous inequality for all
bounded laws. Its excess is the total cutoff mass after exhaustion. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold


def pool (k m : ℕ) (s : ℝ) (f : ℝ → ℝ) :=
  s*supply k m f + (1-s)*((k:ℝ)+m+2)*f 0

def below (k m : ℕ) (s : ℝ) (T : Functional) :=
  ∀ f, Virtual.Test f → T f ≤ pool k m s f

variable {k m n j : ℕ} {s : ℝ} {R S T : Functional}

theorem pool_layers (h : below k m s T) (ht : Virtual.Mass T) {u : ℝ} (hu : u ∈ unit) :
    s*Beta.capped u (k+m+2) (k+1) ≤ T (Virtual.cut u) := by
  have b := h _ (Virtual.cut_test u)
  rw [ht.scale] at b
  change _ ≤ pool k m s ((-1:ℝ) • (fun x : ℝ => min x u)) at b
  rw [pool,supply_mul,capped_mass _ _ hu,Pi.smul_apply,smul_eq_mul,min_eq_left hu.1] at b
  unfold Virtual.cut
  linarith only [b]

theorem after_le (ht : Virtual.Mass T) {L : Law} (h : bounded L) (t : ℝ) :
    T (Virtual.cut (freq L t)) ≤ T (fun x => x)*freq fixed t := by
  rcases lt_or_ge t 1 with ht' | ht'
  · rw [level_one ht',mul_one]
    exact ht.mono fun _ _ => min_le_left _ _
  · rw [level_zero h ht']
    exact (ht.mono (g := fun _ => 0) (fun _ _ => min_le_right _ _)).trans
      (by rw [ht.const,zero_mul]
          exact mul_nonneg (ht.nonneg _ (fun _ hx => hx.1)) (freq_range _ _).1)

theorem weak_law (p : Virtual.Plan (k+m+2) (k+1) R S) (h : below k m s (R+S))
    {L : Law} (hb : bounded L) :
    s*prophet L (k+m+2) (k+1) - online L (k+m+2) (k+1) ≤ S (fun x => x) := by
  have b := p.layers L
  have M := Virtual.total_mass p.mass.1 p.mass.2
  have e := integral_mono ((prophet_integrable L (k+m+2) (k+1)).const_mul s)
    (b.1.add ((freq_int fixed).const_mul (S (fun x => x)))) (fun t => by
      have v := pool_layers h M (show freq L t ∈ unit from freq_range L t)
      rw [Pi.add_apply] at v
      exact v.trans (add_le_add le_rfl (after_le p.mass.2 hb t)))
  simp only [Pi.add_apply] at e
  rw [integral_const_mul,integral_add b.1 ((freq_int fixed).const_mul _),
    integral_const_mul,integral_one,mul_one,b.2] at e
  rw [sub_le_iff_le_add,add_comm (S (fun x => x))]
  exact e.trans (add_le_add (p.online_bound L) le_rfl)

theorem weak (p : Virtual.Plan (k+m+2) (k+1) R S) (h : below k m s (R+S)) :
    value (k+1) (k+m+2) s ≤ S (fun x => x) := by
  refine csSup_le ⟨0,mem_insert _ _⟩ ?_
  rintro _ (rfl|⟨L,hL,rfl⟩)
  · exact p.mass.2.nonneg _ fun _ hx => hx.1
  · exact weak_law p h hL

end
end Prophet58.Regret

/-! Normalize the reward after exhaustion to zero. An auxiliary reward
under the identity and all live supporting lines satisfies a sharp bound. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold

variable {k m : ℕ} {s a : ℝ} {f : ℝ → ℝ} {D : Table}

theorem roof_mono (hf : Continuous f) (ha : a ∈ unit) (hp : 0 < f a) (k m : ℕ) :
    Monotone (roof k m (matrix f)) := by
  intro x y hxy
  obtain ⟨i,hi,j,hj,h⟩ := roof_eq k m (matrix f) y
  rw [h]
  refine (roof_le _ hi hj x).trans ?_
  cases j with
  | zero => exact le_rfl
  | succ j =>
    rw [cell_matrix,cell_matrix]
    exact line_inc hf ha hp _ _ hxy

theorem capped_profile (hf : Continuous f) (ha : a ∈ unit) (hp : 0 < f a)
    (hb : ∀ q ∈ unit, f q ≤ q) (k M : ℕ) :
    ∃ J : Profile, (∀ q ∈ unit, f q ≤ J.f q) ∧ matrix J.f k M ≤ matrix f k M := by
  let g := roof k M (matrix f)
  let t := fun x => min x (g x)
  have cm : Continuous t := continuous_id.min (roof_fixed _ _ _)
  have mo : Monotone t := fun _ _ e => min_le_min e (roof_mono hf ha hp _ _ e)
  have b : ∀ q ∈ unit, f q ≤ t q :=
    fun _ h => le_min (hb _ h) ((supports hf k M).le h)
  have z : 0 ≤ t 0 := by
    obtain ⟨i,_,j,_,e⟩ := roof_eq k M (matrix f) 0
    refine le_min le_rfl ?_
    unfold g
    rw [e]
    cases j with
    | zero =>
      obtain ⟨u,hu,he⟩ := attain hf
      rw [forced_cell hf hu he]
      exact hp.le.trans (he a ha)
    | succ j =>
      rw [cell_matrix]
      exact line_nn hf ha hp _ _ le_rfl
  have cc : ∀ x y z, x+z=2*y → t x+t z ≤ 2*t y := by
    intro x y z hz
    change min x (g x)+min z (g z) ≤ 2*min y (g y)
    rcases le_total y (g y) with u|u
    · rw [min_eq_left u,← hz]
      exact add_le_add (min_le_left _ _) (min_le_left _ _)
    · rw [min_eq_right u]
      exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
        (roof_mid k M (matrix f) _ _ _ hz)
  have H : Under k M (matrix f) t :=
    fun _ hi _ hj x _ => (min_le_right _ _).trans (roof_le _ hi hj x)
  exact ⟨⟨t,cm,mo,z,(hp.trans_le (b a ha)).trans_le (mo ha.2),
    fun _ _ => min_le_left _ _,cc⟩,b,H.dominates cm le_rfl le_rfl⟩

theorem negative (hf : Continuous f) (ha : a ∈ unit)
    (hz : f a ≤ 0) (n j : ℕ) :
    n*f a ≤ dp f n j := by
  induction n generalizing j with
  | zero => simp [time_zero]
  | succ n ih =>
    cases j with
    | zero => rw [slot_zero];exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz
    | succ j =>
      have h := (add_le_add (le_refl (f a))
        (mix_mono ha.1 ha.2 (ih j) (ih (j+1)))).trans (lower hf n j ha)
      rw [Nat.cast_succ]
      unfold mix at h
      linarith only [h]

theorem dual (hs : s ∈ unit) (hf : Continuous f) (h : Under k (m+1) D f)
    (hb : ∀ q ∈ unit, f q ≤ q) :
    pool k m s f ≤ D k (m+1)+value (k+1) (k+m+2) s := by
  obtain ⟨u,hu,hm⟩ := attain hf
  have z : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
  have H := h.dominates hf le_rfl le_rfl
  have N : 0 ≤ (1-s)*((k:ℝ)+m+2) :=
    mul_nonneg (sub_nonneg.mpr hs.2) (by positivity)
  unfold pool
  rcases lt_or_ge 0 (f u) with hp|hp
  · obtain ⟨J,b,c⟩ := capped_profile hf hu hp hb k (m+1)
    have e := mul_le_mul_of_nonneg_left (supply_mono k m hf J.cont b) hs.1
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos N (hb _ z))).trans
      (e.trans ((J.bound k m hs).trans (add_le_add (c.trans H) le_rfl)))
  · have e := supply_mono k m hf (g := fun _ => f u) continuous_const hm
    rw [supply_const] at e
    have g := negative hf hu hp (k+1+(m+1)) (k+1)
    rw [matrix] at H
    push_cast at g
    linarith only [g,H,mul_le_mul_of_nonneg_left e hs.1,
      mul_le_mul_of_nonneg_left (hm _ z) N,zero_le (k+1) (k+m+2) hs]

end
end Prophet58.Regret
