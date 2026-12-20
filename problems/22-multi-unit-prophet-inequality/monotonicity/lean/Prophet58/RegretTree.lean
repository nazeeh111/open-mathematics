import Prophet58.RegretBalance

/-! Evaluate positive linear functionals only on affine functions and
supporting lines. Values outside the unit interval never enter. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold


def average (F : Probe) := F identity / F 1

variable {F : Probe}

theorem ordered (h : Positive F) {f g : Threshold.Test} (a : ∀ x ∈ unit, f x ≤ g x) :
    F f ≤ F g := by
  have b := h (g-f) fun x hx => sub_nonneg.mpr (a x hx)
  rwa [map_sub,sub_nonneg] at b

theorem moments (h : Positive F) : 0 ≤ F identity ∧ F identity ≤ F 1 :=
  ⟨h _ fun _ hx => hx.1,ordered h (fun _ hx => hx.2)⟩

theorem avg_unit (h : Positive F) : average F ∈ unit := by
  have z := moments h
  refine ⟨div_nonneg z.1 (z.1.trans z.2),?_⟩
  rcases (z.1.trans z.2).eq_or_lt with b|b
  · rw [average,← b,div_zero]
    exact zero_le_one
  · exact (div_le_iff₀ b).mpr (by rw [one_mul];exact z.2)

theorem avg_total (h : Positive F) : F 1 * average F = F identity := by
  have z := moments h
  rcases (z.1.trans z.2).eq_or_lt with b|b
  · rw [← b,zero_mul]
    exact le_antisymm z.1 (z.2.trans_eq b.symm)
  · exact mul_div_cancel₀ _ b.ne'

def affineTest (s r : ℝ) : Threshold.Test :=
  ⟨fun x => mix x s r,by unfold mix;fun_prop⟩

theorem linear (h : Positive F) (s r : ℝ) :
    F (affineTest s r) = F 1 * mix (average F) s r := by
  have e : affineTest s r = (s-r) • identity + r • (1:Threshold.Test) := by
    ext q
    change mix q s r = (s-r)*q+r*1
    unfold mix
    ring
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← avg_total h]
  unfold mix
  ring

theorem on_cells (h : Positive F) (D : Table) (j b : ℕ) :
    F (cells D j b) = F 1 * cell D j b (average F) := by
  have e (q : ℝ) :
      cell D j b q = mix q (cell D j b 1) (cell D j b 0) := by
    cases b with
    | zero => simp only [cell,mix];ring
    | succ b => simp only [cell,mix];ring
  have g : cells D j b = affineTest (cell D j b 1) (cell D j b 0) := by
    ext q
    exact e q
  rw [g,linear h,← e]

theorem support (h : Positive F) (g : Threshold.Test) (v : Virtual.Test g) :
    F 1 * g (average F) ≤ F g := by
  obtain ⟨s,r,e,u⟩ := v.line _ (avg_unit h)
  rw [← e,← linear h]
  exact ordered h u

end
end Prophet58.Regret

/-! Recover a tree using the mean at each live state and one mean on
the pooled suffix. The value of each test is computed by running
the balance identity on its own continuation table. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold


variable {k m : ℕ} {s : ℝ}

def plan (p : Table) : ℕ → ℕ → Functional
  | 0, _ => 0
  | j+1, 0 => Virtual.point (j+1) (p j 0)
  | j+1, b+1 => Virtual.node (p j (b+1)) (plan p j (b+1)) (plan p (j+1) b)
termination_by j b => (j,b)

def testTable (p : Table) (f : ℝ → ℝ) : Table :=
  fun j b => plan p (j+1) b f

theorem entry (p : Table) (f : ℝ → ℝ) (j b : ℕ) :
    cell (testTable p f) j b (p j b) = f (p j b) := by
  cases b with
  | zero =>
    rw [cell,testTable,plan,Virtual.point,Nat.cast_succ,mul_div_cancel_left₀ _ (by positivity)]
  | succ b =>
    have e : prev (testTable p f) j (b+1) = plan p j (b+1) f := by
      cases j with
      | zero => rw [prev,plan];rfl
      | succ j => rfl
    rw [cell,e,testTable,plan,Virtual.node]
    exact add_sub_cancel_right _ _

theorem realization (p : Table) (h : ∀ i b, p i b ∈ unit) {a : ℝ} (ha : a ∈ unit)
    (j b : ℕ) :
    ∃ S, Virtual.Plan (j+b) j (plan p j b) S ∧
      ∀ g, S g = S (fun _ => 1)*g a := by
  induction j generalizing b with
  | zero =>
    rw [zero_add,plan]
    refine ⟨_,.past b a ha,?_⟩
    intro g
    rw [Virtual.point,Virtual.point,mul_one]
  | succ j ih =>
    induction b with
    | zero =>
      rw [Nat.add_zero,plan]
      refine ⟨0,.uniform _ _ (h j 0) le_rfl,?_⟩
      intro g
      simp
    | succ b ib =>
      obtain ⟨L,l,eq⟩ := ih (b+1)
      obtain ⟨R,r,er⟩ := ib
      rw [show j+(b+1)=j+1+b by omega] at l
      rw [Nat.add_succ,plan]
      refine ⟨_,.step _ (h _ _) l r,?_⟩
      intro g
      simp only [Virtual.blend,eq g,er g,mix]
      ring

namespace Allocation
variable (B : Allocation k m s)

def whereAt (j b : ℕ) : Index k (m+1) :=
  (⟨min j k,Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ⟨min b (m+1),Nat.lt_succ_of_le (min_le_right _ _)⟩)

def rates : Table := fun j b => average (B.live (whereAt j b))

theorem rates_in (j b : ℕ) : B.rates j b ∈ unit := avg_unit (B.pos _)

theorem local_mean (i : Index k (m+1)) : B.rates i.1 i.2 = average (B.live i) := by
  have h : whereAt i.1 i.2 = i := by
    ext
    · exact min_eq_left (Nat.le_of_lt_succ i.1.isLt)
    · exact min_eq_left (Nat.le_of_lt_succ i.2.isLt)
  rw [rates,h]

theorem compute (g : ℝ → ℝ) : plan B.rates (k+1) (m+1) g =
    ∑ i, B.live i 1 * g (average (B.live i)) := by
  let D := testTable B.rates g
  change D k (m+1) = _
  rw [← B.root D]
  apply Finset.sum_congr rfl
  intro i _
  rw [on_cells (B.pos i),← B.local_mean i]
  exact congrArg (fun x => B.live i 1 * x) (entry B.rates g i.1 i.2)

end Allocation

end
end Prophet58.Regret
