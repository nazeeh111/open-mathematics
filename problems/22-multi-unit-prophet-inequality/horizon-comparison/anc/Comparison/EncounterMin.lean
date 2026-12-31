import Comparison.EncounterBirth
import Comparison.EncounterGoal

/-! An explicit minimizing split at every meeting of the two paths.
This is a signed comparison. The minimizing parameters are not
posterior probabilities in a simulation. -/

namespace Prophet58.Encounter
open MeasureTheory Set IID
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6200

theorem tangent (n : ℕ) {x y : ℝ} (u : 0 ≤ x) (v : 0 ≤ y) :
    ((n:ℝ)+1)*x*y^n ≤ x^(n+1)+(n:ℝ)*y^(n+1) := by
  induction n with
  | zero => simp
  | succ n h =>
    have f : 0 ≤ (x-y)*(x^(n+1) - y^(n+1)) := by
      rcases le_total x y with a|a
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a)
          (sub_nonpos.mpr (pow_le_pow_left₀ u a _))
      exact mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr (pow_le_pow_left₀ v a _))
    rw [Nat.cast_succ]
    simp only [pow_succ] at h f ⊢
    linarith only [f, mul_le_mul_of_nonneg_right h v]

def splitAt (A B : ℝ) : ℝ := if A < B then A/B else 1

theorem range {A B : ℝ} (a : 0 ≤ A) : splitAt A B ∈ Icc (0:ℝ) 1 := by
  unfold splitAt
  split
  next h =>
    have b := a.trans_lt h
    exact ⟨div_nonneg a b.le,(div_le_one b).mpr h.le⟩
  exact ⟨zero_le_one,le_rfl⟩

def profit (m : ℕ) (A B d : ℝ) :=
  takeMass m d * A - passMass m d * B

theorem capped (m : ℕ) {d A B : ℝ} (b : 0 ≤ B) (f : B ≤ A)
    (e : d ∈ Icc (0:ℝ) 1) :
    profit m A B d ≤ profit m A B 1 := by
  have h := mul_le_mul_of_nonneg_left (tangent (m+1) zero_le_one e.1) b
  have l := mul_le_mul_of_nonneg_left (take_range m e).2 (sub_nonneg.mpr f)
  unfold profit takeMass passMass
  unfold takeMass at l
  rw [one_pow,one_pow]
  rw [one_pow,Nat.cast_succ] at h
  linarith only [h,l]

theorem max_profit (m : ℕ) {d A B : ℝ} (a : 0 ≤ A) (b : 0 ≤ B)
    (e : d ∈ Icc (0:ℝ) 1) :
    profit m A B d ≤ profit m A B (splitAt A B) := by
  unfold splitAt
  split
  next h =>
    have bp := a.trans_lt h
    let x := A/B
    have u : 0 ≤ x := div_nonneg a bp.le
    have f : A = B*x := (mul_div_cancel₀ A bp.ne').symm
    change profit m A B d ≤ profit m A B x
    rw [f]
    have z := mul_le_mul_of_nonneg_left (tangent (m+1) u e.1) b
    rw [Nat.cast_succ] at z
    unfold profit takeMass passMass
    simp only [pow_succ] at z ⊢
    linarith only [z]
  next h => exact capped m b (le_of_not_gt h) e

def go (L : Law) (j b : ℕ) (p : ℝ) :=
  p * (density L (j+b) j - flux L (j+b) j)

def stay (L : Law) (j b : ℕ) (p : ℝ) :=
  (1-p) * flux L (j+b) j

def choice (L : Law) (j b : ℕ) (p : ℝ) :=
  splitAt (go L j b p) (stay L j b p)

theorem winner (L : Law) (m j b : ℕ) {p d : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1) (hd : d ∈ Icc (0:ℝ) 1) :
    let x := choice L j b p
    x ∈ Icc (0:ℝ) 1 ∧
    edge L j b p (takeMass m x) (passMass m x) ≤
      edge L j b p (takeMass m d) (passMass m d) := by
  dsimp only [choice]
  have l := flux_bounds L (j+b) j
  have a : 0 ≤ go L j b p := mul_nonneg hp.1 (sub_nonneg.mpr l.2)
  have u : 0 ≤ stay L j b p := mul_nonneg (sub_nonneg.mpr hp.2) l.1
  refine ⟨range a,?_⟩
  have h := max_profit m a u hd
  rw [edge_eq,edge_eq]
  unfold profit go stay at *
  linarith only [h]

def bill (L : Law) (m : ℕ) : Tree → ℕ → ℕ → ℝ
  | .full _, _, _ => 0
  | .forced _ _, _, _ => 0
  | .step p _ _ s r, j, b =>
    let d := choice L (j-1) (b-1) p
    edge L (j-1) (b-1) p (takeMass m d) (passMass m d) +
      mix p (bill L m s (j-1) b) (bill L m r j (b-1))

variable {k m j b : ℕ} {t : Tree} {F : Functional}
theorem adapt (L : Law) (a : Allocated m t F) (e : Fits j b t) :
    (∃ t', Allocated m t' F ∧ Fits j b t' ∧ total L t' j b = bill L m t j b) ∧
    bill L m t j b ≤ total L t j b := by
  induction a generalizing j b with
  | full l =>
    exact ⟨⟨_,.full _,e,rfl⟩,le_rfl⟩
  | forced j P h =>
    exact ⟨⟨_,.forced _ P h,e,rfl⟩,le_rfl⟩
  | step P d l u _ _ hs hr =>
    cases e with
    | @step j b _ _ _ _ _ left right =>
      obtain ⟨⟨s,sa,sf,se⟩,es⟩ := hs left
      obtain ⟨⟨r,ra,rf,re⟩,er⟩ := hr right
      have p := rate_range P
      obtain ⟨ok,le⟩ := winner L m j b p (d:=d) ⟨l,u⟩
      refine ⟨⟨_,.step P _ ok.1 ok.2 sa ra,.step _ _ _ sf rf,?_⟩,?_⟩
      · simp only [total,bill,Nat.add_sub_cancel,se,re,takeMass,passMass]
      simpa only [bill,total,Nat.add_sub_cancel,takeMass,passMass] using
        add_le_add le (mix_mono p.1 p.2 es er)

theorem affordable (C : Calibration k m) {z : ℝ}
    (f : ∀ L : Law, bill L m C.t (k+1) (m+2) ≤ mean L * (deficit C.t-z)) :
    Affordable k m (val (k+1) (k+m+3)) z C.J := by
  intro L
  obtain ⟨⟨t,a,v,e⟩,_⟩ := adapt L C.allocated C.fit
  refine ⟨t,a,v,?_⟩
  rw [e,← C.exact_deficit]
  exact f L

#print axioms adapt
#print axioms affordable
end
end Prophet58.Encounter
