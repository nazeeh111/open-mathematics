import Prophet58.Support
import Prophet58.Feedback

/-!
Read the balance identities backwards through a policy. For each test
function, take the table of future rewards at all states. Its cell costs
integrate to the requested immediate rewards, so the root identity
evaluates the full sum of label integrals.
-/

namespace Prophet58.Threshold
noncomputable section

def policy (P : ℕ → ℕ → Label) : ℕ → ℕ → Functional
  | 0, _ => fun _ => 0
  | j+1, 0 => fun f => ((j:ℝ)+1) * (P j 0).avg f
  | j+1, b+1 => join (P j (b+1)) (policy P j (b+1)) (policy P (j+1) b)
termination_by j b => (j,b)

def table (P : ℕ → ℕ → Label) (g : ℝ → ℝ) : Table :=
  fun j b => policy P (j+1) b g

theorem prev_table (P : ℕ → ℕ → Label) (g : ℝ → ℝ) (j b : ℕ) :
    prev (table P g) j b = policy P j b g := by
  cases j with
  | zero => rw [prev,policy]
  | succ j => rfl

theorem paid (P : ℕ → ℕ → Label) (g : ℝ → ℝ) (j b : ℕ) :
    cell (table P g) j b (P j b).rate = (P j b).avg g := by
  cases b with
  | zero =>
    rw [cell,table,policy,mul_div_cancel_left₀ _ (by positivity)]
  | succ b =>
    rw [cell,prev_table,table,policy,join]
    exact add_sub_cancel_right _ _

variable {k m : ℕ} {A : Maximizer k m} {B : Balanced A}
namespace Matched
variable (R : Matched B)

def atState (j b : ℕ) : Index k (m+1) :=
  (⟨min j k,Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ⟨min b (m+1),Nat.lt_succ_of_le (min_le_right _ _)⟩)

def labels (j b : ℕ) : Label := R.P (atState j b)

theorem restricted (i : Index k (m+1)) : R.labels i.1 i.2 = R.P i := by
  have h : atState i.1 i.2 = i := by
    ext
    · exact min_eq_left (Nat.le_of_lt_succ i.1.isLt)
    · exact min_eq_left (Nat.le_of_lt_succ i.2.isLt)
  rw [labels,h]

theorem available (j b : ℕ) :
    Schedule A.p j b (policy R.labels j b) := by
  induction j generalizing b with
  | zero => rw [policy]; exact .exhausted b
  | succ j ih =>
    induction b with
    | zero =>
      rw [policy]
      exact .forced j (R.labels j 0) (R.terminal _ rfl)
    | succ b ib =>
      have e : 0 < (atState (k := k) (m := m) j (b+1)).2.val :=
        lt_min (Nat.succ_pos _) (Nat.succ_pos _)
      rw [policy]
      exact .visit (R.labels j (b+1)) (R.rate_pos _) (R.rate_cap _ e)
        (R.interior _ e) (ih _) ib

theorem total (g : Test) : supply k m g =
    supply k m A.f * policy R.labels (k+1) (m+1) g := by
  let D := table R.labels g
  change supply k m g = supply k m A.f * D k (m+1)
  rw [← B.constant,← B.root]
  apply Finset.sum_congr rfl
  intro i _
  rw [R.measure_cell D i,R.reads i g,← R.restricted i]
  exact congrArg _ (paid R.labels g i.1 i.2).symm

end Matched

theorem labels_exist (A : Maximizer k m) :
    A.p < 1 ∧ ∃ J, Schedule A.p (k+1) (m+1) J ∧
    ∀ f, Continuous f → J f = (supply k m A.f)⁻¹ * supply k m f := by
  obtain ⟨B⟩ := balanced A
  obtain ⟨R⟩ := match_all B
  refine ⟨R.cap_strict,_,R.available _ _,?_⟩
  intro f hf
  have h := R.total ⟨f,hf⟩
  change supply k m f = supply k m A.f * policy R.labels (k+1) (m+1) f at h
  rw [h,← mul_assoc,inv_mul_cancel₀ A.fee_pos.ne',one_mul]

theorem pricing_schedule (A : Maximizer k (m+1)) :
    A.p < 1 ∧ ∃ J, Schedule A.p (k+1) (m+2) J ∧
      Pooled k m (supply k (m+1) A.f)⁻¹ J := by
  obtain ⟨hp,J,h,hp'⟩ := labels_exist A
  exact ⟨hp,J,h,fun f hf => (hp' _ hf).trans (by rw [supplied k m f])⟩

end
end Prophet58.Threshold
