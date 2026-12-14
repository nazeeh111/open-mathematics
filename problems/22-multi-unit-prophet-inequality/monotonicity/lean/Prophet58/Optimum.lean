import Prophet58.Supply

/-!
Attainment of the supporting-line optimum on a compact set.
The final upper comparison applies to tables of either sign.
-/

namespace Prophet58.Threshold
noncomputable section
open Set

def Boxed (k M : ℕ) (D : Table) := D ∈ Icc (0 : Table) (fun _ _ => 1) ∧ D k M = 1

def Optimal (k m : ℕ) (D : Table) :=
  Boxed k (m+1) D ∧ ∀ T, Boxed k (m+1) T →
    supply k m (roof k (m+1) T) ≤ supply k m (roof k (m+1) D)

def value (k m : ℕ) (D : Table) := supply k m (roof k (m+1) D)

variable {k m M j b : ℕ} {D T : Table} {f : ℝ → ℝ} {q a : ℝ}

theorem optimum (k m : ℕ) : ∃ D, Optimal k m D := by
  let E := {D : Table | Boxed k (m+1) D}
  have hs : IsCompact E := by
    have c : Continuous (fun D : Table => D k (m+1)) :=
      (continuous_apply (m+1)).comp (continuous_apply k)
    exact isCompact_Icc.inter_right (isClosed_eq c continuous_const)
  have he : E.Nonempty := ⟨fun _ _ => 1, ⟨fun _ _ => zero_le_one,le_rfl⟩,rfl⟩
  obtain ⟨D,hd,h⟩ := hs.exists_isMaxOn he (supply_cont k m).continuousOn
  exact ⟨D,hd,fun _ ht => h ht⟩

def truncate (k M : ℕ) (D : Table) : Table := fun i b => D (min i k) (min b M)

theorem truncate_eq (D : Table) (hj : j ≤ k) (hb : b ≤ M) :
    truncate k M D j b = D j b := by simp [truncate,min_eq_left hj,min_eq_left hb]

theorem truncate_under (h : Under k M D f) : Under k M (truncate k M D) f := by
  intro j hj b hb q hq
  apply le_trans (h j hj b hb q hq)
  cases b with
  | zero => rw [cell,cell,truncate_eq D hj hb]
  | succ b =>
    rw [cell,cell,truncate_eq D hj hb,truncate_eq D hj (Nat.le_of_succ_le hb)]
    cases j with
    | zero => rw [prev,prev]
    | succ j => rw [prev,prev,truncate_eq D (Nat.le_of_succ_le hj) hb]

theorem Optimal.compare (opt : Optimal k m D) (hb : Boxed k (m+1) T)
    (hf : Continuous f) (h : Under k (m+1) T f) : supply k m f ≤ value k m D :=
  (supply_mono k m hf (roof_fixed k (m+1) T) (fun _ hq => h.le hq)).trans (opt.2 _ hb)

theorem Optimal.normalized (opt : Optimal k m D) (hf : Continuous f)
    (hp : 0 < supply k m f) (h : Under k (m+1) T f) :
    supply k m f ≤ value k m D * T k (m+1) := by
  obtain ⟨a,ha,hp'⟩ := supply_pos_at hp hf
  have t : 0 < matrix f k (m+1) := root_pos hf ha hp' _ _
  have t' := h.dominates hf le_rfl le_rfl
  have u := t.trans_le t'
  let W := truncate k (m+1) (matrix f)
  have hW := truncate_under (supports hf k (m+1))
  have root : W k (m+1) = matrix f k (m+1) := truncate_eq _ le_rfl le_rfl
  have r : Boxed k (m+1) ((matrix f k (m+1))⁻¹ • W) := by
    constructor
    · constructor
      · intro j b
        exact mul_nonneg (inv_nonneg.mpr t.le)
          (matrix_box hf ha hp' (min_le_right j k) (min_le_right b (m+1))).1
      · intro j b
        change (matrix f k (m+1))⁻¹ * W j b ≤ 1
        rw [inv_mul_le_iff₀ t,mul_one]
        exact (matrix_box hf ha hp' (min_le_right j k) (min_le_right b (m+1))).2
    · change (matrix f k (m+1))⁻¹ * W k (m+1) = 1
      rw [root,inv_mul_cancel₀ t.ne']
  have w := opt.compare r (continuous_const.mul hf) (hW.smul (inv_nonneg.mpr t.le))
  change supply k m ((matrix f k (m+1))⁻¹ • f) ≤ value k m D at w
  rw [supply_mul,inv_mul_le_iff₀ t,mul_comm] at w
  have e := (mul_pos_iff_of_pos_right t).mp (hp.trans_le w)
  exact w.trans (mul_le_mul_of_nonneg_left t' e.le)

theorem Optimal.positive (opt : Optimal k m D) : 0 < value k m D := by
  have hp : 0 < supply k m (fun _ => 1) := by rw [unit_mass]; positivity
  have v := opt.normalized continuous_const hp (supports continuous_const k (m+1))
  have r := root_pos continuous_const (a := 0) ⟨le_rfl,zero_le_one⟩
    (show (0:ℝ) < 1 from zero_lt_one) k (m+1)
  exact (mul_pos_iff_of_pos_right r).mp (hp.trans_le v)

/-- Positivity can be removed by adding a multiple of the maximizer. -/
theorem Optimal.arbitrary (opt : Optimal k m D) (hf : Continuous f)
    (h : Under k (m+1) T f) :
    supply k m f ≤ value k m D * T k (m+1) := by
  let t := (|supply k m f| + 1) / value k m D
  have hv := opt.positive
  have ht : 0 < t := div_pos (by positivity) hv
  have eq : t * value k m D = |supply k m f|+1 := div_mul_cancel₀ _ hv.ne'
  let g := roof k (m+1) D
  have hg : Continuous g := roof_fixed _ _ _
  have cg : Continuous (t • g) := continuous_const.mul hg
  have es : supply k m (f+t • g) = supply k m f + t*value k m D := by
    rw [supply_add k m hf cg,supply_mul]; rfl
  have hpos : 0 < supply k m (f+t • g) := by
    rw [es,eq]
    linarith only [neg_le_abs (supply k m f)]
  have u := opt.normalized (hf.add cg) hpos
    (h.add ((roof_under k (m+1) D).smul ht.le))
  change supply k m (f+t • g) ≤ value k m D * (T+t • D) k (m+1) at u
  rw [es,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,opt.1.2] at u
  linarith only [u]

theorem Optimal.dp_root (opt : Optimal k m D) : matrix (roof k (m+1) D) k (m+1) = 1 := by
  have c := roof_fixed k (m+1) D
  have hi := (roof_under k (m+1) D).dominates c le_rfl le_rfl
  have hlo := opt.arbitrary c (supports c k (m+1))
  apply le_antisymm (hi.trans_eq opt.1.2)
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact hlo) opt.positive

end
end Prophet58.Threshold
