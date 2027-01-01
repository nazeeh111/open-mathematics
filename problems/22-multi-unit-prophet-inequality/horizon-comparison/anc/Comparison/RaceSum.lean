import Comparison.Race

/-! Two finite summations by parts. Work with zero-based indices
inside the rectangle, counting one extra place and one extra pass
when evaluating a continuation value. -/
namespace Prophet58.Race
open Finset
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 6100

def box (K M : ℕ) (A : Field) := ∑ i ∈ range K, ∑ b ∈ range M, A i b

variable {K M k m : ℕ} {p y u v f : Field}

theorem box_le (h : ∀ i < K, ∀ b < M, u i b ≤ v i b) :
    box K M u ≤ box K M v :=
  sum_le_sum fun i a => sum_le_sum fun b c => h i (mem_range.mp a) b (mem_range.mp c)

theorem box_eq (h : ∀ i < K, ∀ b < M, u i b = v i b) :
    box K M u = box K M v :=
  sum_congr rfl fun i a => sum_congr rfl fun b c => h i (mem_range.mp a) b (mem_range.mp c)

theorem telescope (K M : ℕ) (a d : Field) :
    box K M (fun i b => (a (i+1) b-a i b)+(d i (b+1)-d i b)) =
    (∑ b ∈ range M, (a K b-a 0 b)) + ∑ i ∈ range K, (d i M-d i 0) := by
  unfold box
  simp only [sum_add_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_range_sub (fun i => a i b) K
  exact sum_congr rfl fun i _ => sum_range_sub (d i) M

def Recurses (p u f : Field) : Prop :=
  (∀ b, u 0 b = 0) ∧ (∀ i, u (i+1) 0 = 0) ∧
  ∀ i b, u (i+1) (b+1) = f i b + mix (p i b) (u i (b+1)) (u (i+1) b)

theorem Plan.reward (g : Plan (k+1) M p y) (h : Recurses p u f) :
    box (k+1) M (fun i b => visits y i b * f i b) = u (k+1) M := by
  let a : Field := fun i b => takes y i b * u i (b+1)
  let d : Field := fun i b => skips y i b * u (i+1) b
  refine (box_eq (v:=fun i b => (a (i+1) b-a i b)+(d i (b+1)-d i b)) ?_).trans
    ((telescope _ _ a d).trans ?_)
  · intro i hi b hb
    obtain ⟨s,q⟩ := g.branches hi hb
    dsimp only [a,d]
    rw [s,q,h.2.2 i b]
    unfold mix
    rw [incoming y i b]
    ring
  · have r (i : ℕ) (e : i < k+1) :
        d i M - d i 0 = if i=k then u (k+1) M else 0 := by
      dsimp only [d]
      rw [g.first e,h.2.1,mul_zero,sub_zero]
      by_cases f : i=k
      · subst i; simp
      simp [f]
    have w : ∀ b, a (k+1) b - a 0 b = 0 := by
      intro b
      simp only [a,g.empty,h.1,zero_mul,mul_zero,sub_zero]
    rw [sum_congr rfl (fun i e => r i (mem_range.mp e))]
    simp [w]

theorem reversed (u h : Field)
    (hz : ∀ b, h 0 b = 0) (ht : ∀ i, h (i+1) 0 = h 1 0)
    (h0 : 0 ≤ h 1 0)
    (side : ∀ b < M, 0 ≤ u (k+1) b) (last : ∀ i < k+1, 0 ≤ u i M)
    (grow : ∀ i ≤ k, ∀ b < M, h (i+1) (b+1) ≤ h (i+1) b ∧
      h i (b+1) ≤ h (i+1) (b+1)) :
    box (k+1) M (fun i b =>
      (u i b-u i (b+1))*(h (i+1) (b+1)-h i (b+1)) +
      (u i b-u (i+1) b)*(h (i+1) b-h (i+1) (b+1))) ≤
      h 1 0 * u 0 0 := by
  let a : Field := fun i b => u i b*(h i (b+1)-h i b)
  let d : Field := fun i b => u i b*(h i b-h (i+1) b)
  refine le_trans (le_of_eq (box_eq
    (v:=fun i b => (a (i+1) b-a i b)+(d i (b+1)-d i b))
    (fun i _ b _ => by dsimp [a,d];ring))) ?_
  rw [telescope]
  have dl : (∑ b ∈ range M, (a (k+1) b-a 0 b)) ≤ 0 := by
    apply sum_nonpos
    intro b e
    dsimp [a]
    rw [hz,hz,sub_zero,mul_zero,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (side _ (mem_range.mp e))
      (sub_nonpos.mpr (grow _ le_rfl _ (mem_range.mp e)).1)
  have up (i : ℕ) (e : i < k+1) : d i M ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (last _ e)
    apply sub_nonpos.mpr
    cases M with
    | zero =>
      cases i with
      | zero => rw [hz]; exact h0
      | succ i => rw [ht i,ht (i+1)]
    | succ b => exact (grow _ (Nat.le_of_lt_succ e) b (by omega)).2
  have init (i : ℕ) : d i 0 = if i=0 then -(h 1 0*u 0 0) else 0 := by
    cases i with
    | zero => simp [d,hz,mul_comm]
    | succ i =>
      dsimp only [d]
      rw [ht i,ht (i+1)]
      simp
  rw [sum_sub_distrib] at dl
  rw [sum_sub_distrib]
  have low := sum_nonpos (s:=range (k+1)) (f:=fun i => d i M)
    (fun i e => up i (mem_range.mp e))
  simp only [init]
  simp
  linarith only [dl,low]

#print axioms Plan.reward
#print axioms reversed
end
end Prophet58.Race
