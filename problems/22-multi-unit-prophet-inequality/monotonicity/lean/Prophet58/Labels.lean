import Prophet58.Capped
import Prophet58.Slice
import Prophet58.Simulation
import Prophet58.Entropy

/-!
Visits carry probability measures on [0,1]. The sum of their integrals
with the visit probabilities is a functional on continuous functions.
A forced suffix can use the distribution pooled over its positions.
The allocation and its pooled law are inputs here. The conclusions
include the shorter target layer and both exact mass constraints.
-/

namespace Prophet58
noncomputable section
open MeasureTheory

abbrev Functional := (ℝ → ℝ) → ℝ

def join (P : Label) (S R : Functional) : Functional :=
  fun F => P.avg F + mix P.rate (S F) (R F)

/-- The rejection budget is m+2. The number d in a step is the
cutoff for the beta multiplier itself. This covers the cleared state
by taking d=0. -/
inductive Allocated (m : ℕ) : Tree → Functional → Prop where
  | full (l : ℝ) : Allocated m (.full l) (fun _ => 0)
  | forced (j : ℝ) (P : Label) (hj : 0 ≤ j) :
      Allocated m (.forced j (j*(1-P.rate))) (fun F => j*P.avg F)
  | step {s r : Tree} {S R : Functional} (P : Label) (d : ℝ)
      (hd : 0 ≤ d) (hd' : d ≤ 1) (hs : Allocated m s S) (hr : Allocated m r R) :
      Allocated m (.step P.rate (((m:ℝ)+2)*d^(m+1)) (((m:ℝ)+1)*d^(m+2)) s r)
       (join P S R)

def aggregate (k m : ℕ) (F : ℝ → ℝ) :=
  ((k:ℝ)+m+3) * (Beta.norm k (m+1) *
    (∫ p in (0:ℝ)..1, Beta.dens k (m+1) p * F p))

def Pooled (k m : ℕ) (r : ℝ) (A : Functional) : Prop :=
  ∀ F, Continuous F → A F = r * aggregate k m F

theorem rate_range (P : Label) : 0 ≤ P.rate ∧ P.rate ≤ 1 := by
  have h := P.finite (g := fun x => x) continuous_id
  constructor
  · exact integral_nonneg_of_ae (P.support.mono (fun x hx => hx.1))
  · have t := integral_mono_ae h (integrable_const (1:ℝ))
      (P.support.mono (fun x hx => hx.2))
    simpa [Label.rate,Label.avg] using t

theorem allocated_target {m : ℕ} {t : Tree} {A : Functional} (h : Allocated m t A)
    (q : ℝ) :
    A (Beta.slice m q 0 1) ≤ target ((m:ℝ)+2) q t := by
  induction h with
  | full => exact le_rfl
  | forced j P hj =>
    have u := Beta.slice_label m P q (le_refl 0) zero_le_one
    simp only [layer,one_pow,zero_pow (show m+1≠0 by omega),
        zero_pow (show m+2≠0 by omega), sub_zero,mul_one] at u
    have a := mul_le_mul_of_nonneg_left (u.trans (min_le_right _ _)) hj
    simp only [target]
    exact a.trans (le_of_eq (by ring))
  | step P d hd hd' hs hr is ir =>
    exact add_le_add (Beta.slice_split m P q d hd hd')
      (mix_mono (rate_range P).1 (rate_range P).2 is ir)

theorem beta_target {k m : ℕ} {t : Tree} {A : Functional} {r q : ℝ}
    (h : Allocated m t A) (hp : Pooled k m r A) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ((m:ℝ)+2) * (r*Beta.capped q (k+m+2) (k+1)) ≤ target ((m:ℝ)+2) q t := by
  have b : (∫ p in (0:ℝ)..1, Beta.dens k (m+1) p * Beta.slice m q 0 1 p) =
      ((m:ℝ)+1)*((m:ℝ)+2)*Beta.splitIntegral k m q := by
    unfold Beta.splitIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro p _
    dsimp only [Beta.dens,Beta.slice,Beta.densityTerm]
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  have e := allocated_target h q
  rw [hp _ (Beta.continuous_slice _ _ _ _), aggregate,b] at e
  rw [Beta.split_benchmark k m hq hu]
  exact le_trans (le_of_eq (by ring)) e

theorem aggregate_one (k m : ℕ) :
    aggregate k m (fun _ => 1) = (k:ℝ)+m+3 := by
  have e := Beta.normalized k (m+1)
  unfold Beta.mass at e
  simp only [aggregate,mul_one,e]

theorem aggregate_id (k m : ℕ) : aggregate k m (fun x => x) = (k:ℝ)+1 := by
  have f : (fun x => Beta.dens k (m+1) x*x) = Beta.dens (k+1) (m+1) := by
    funext x
    unfold Beta.dens
    rw [pow_succ]
    ring
  have n := Beta.normalized (k+1) (m+1)
  have l := Beta.left_coeff k (m+1)
  rw [Nat.cast_succ,show (k:ℝ)+(m+1)+2=k+m+3 by ring] at l
  unfold aggregate
  rw [f,← mul_assoc,← l]
  change _ * _ * Beta.mass _ _ = _
  rw [mul_comm (Beta.norm _ _) _,mul_assoc,n,mul_one]

theorem allocated_mean {m k b : ℕ} {t : Tree} {A : Functional}
    (ha : Allocated m t A) (hf : Fits k b t) :
    A (fun x => x) + deficit t = k ∧ A (fun _ => 1) + unused t = (k:ℝ)+b := by
  induction ha generalizing k b with
  | full l =>
    cases hf
    simp [deficit,unused]
  | forced j P hj =>
    cases hf
    simp only [deficit,unused,Nat.cast_succ,Nat.cast_zero,Label.rate,Label.avg,
      integral_const,measureReal_univ_eq_one,one_smul]
    constructor <;> ring
  | step P d hd hd' hs hr ihl ihr =>
    cases hf with
    | step _ _ _ h₁ h₂ =>
      obtain ⟨l1,l2⟩ := ihl h₁
      obtain ⟨r1,r2⟩ := ihr h₂
      simp only [join,deficit,unused]
      constructor
      · rw [add_assoc,← mix_add,l1,r1,Nat.cast_succ]
        unfold mix Label.rate
        ring
      · rw [add_assoc,← mix_add,l2,r2]
        simp only [Label.avg,integral_const,measureReal_univ_eq_one,one_smul,Nat.cast_succ,mix]
        ring

theorem exact_masses {m k : ℕ} {t : Tree} {A : Functional} {r : ℝ}
    (ha : Allocated m t A) (hf : Fits (k+1) (m+2) t) (hp : Pooled k m r A) :
    deficit t = (k+1:ℝ)*(1-r) ∧ unused t = ((k:ℝ)+m+3)*(1-r) := by
  obtain ⟨u,v⟩ := allocated_mean ha hf
  rw [hp (fun x => x) continuous_id,aggregate_id] at u
  rw [hp (fun _ => 1) continuous_const,aggregate_one] at v
  push_cast at *
  constructor <;> linarith

end
end Prophet58
