import Prophet58.Calibrated

/-! Run through the rectangle in the opposite direction from the
comparison path. An entry y(i,b) counts paths which still have at
least i+1 places at the rejection with b+1 passes remaining.
Success and rejection masses are adjacent differences. -/
namespace Prophet58.Race
open Set Finset
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000

abbrev Field := ℕ → ℕ → ℝ

def tail (K M : ℕ) (p : Field) (i b : ℕ) : ℝ :=
  if h : i < K ∧ b < M then
    mix (p i b) (tail K M p (i+1) b) (tail K M p i (b+1))
  else if i < K then 1 else 0
termination_by K-i+(M-b)
decreasing_by all_goals omega

def takes (y : Field) (i b : ℕ) := y i (b+1) - y i b
def skips (y : Field) (i b : ℕ) := y i b - y (i+1) b
def visits (y : Field) (i b : ℕ) := y i (b+1) - y (i+1) b

variable {K M i b : ℕ} {p y : Field}

structure Plan (K M : ℕ) (p y : Field) : Prop where
  side : ∀ b, y K b = 0
  top : ∀ i < K, y i M = 1
  move : ∀ i < K, ∀ b < M, y i b = mix (p i b) (y (i+1) b) (y i (b+1))
  inc : ∀ i < K, ∀ b < M, y (i+1) b ≤ y i b ∧ y i b ≤ y i (b+1)
  unit : ∀ i ≤ K, ∀ b ≤ M, y i b ∈ Icc (0:ℝ) 1

theorem ordered (hp : ∀ i < K, ∀ b < M, p i b ∈ Icc (0:ℝ) 1) :
    Plan K M p (tail K M p) := by
  let f := tail K M p
  have side (b : ℕ) : f K b = 0 := by rw [show f K b = tail K M p K b by rfl, tail]; simp
  have top (i : ℕ) (h : i < K) : f i M = 1 := by
    rw [show f i M = tail K M p i M by rfl, tail]; simp [h]
  have move (i : ℕ) (h : i < K) (b : ℕ) (l : b < M) :
      f i b = mix (p i b) (f (i+1) b) (f i (b+1)) := by
    rw [show f i b = tail K M p i b by rfl,tail,dif_pos ⟨h,l⟩]
  have all : ∀ i ≤ K, ∀ b ≤ M, f i b ∈ Icc (0:ℝ) 1 ∧
      (i < K → f (i+1) b ≤ f i b) ∧ (b < M → f i b ≤ f i (b+1)) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => simp [side]
    | of_succ i h ih =>
      intro b hb
      induction hb using Nat.decreasingInduction with
      | self =>
        rw [top i h]
        exact ⟨⟨zero_le_one,le_rfl⟩,fun _ => (ih M le_rfl).1.2,fun u => False.elim (lt_irrefl _ u)⟩
      | of_succ b l ib =>
        have d := ((ih b l.le).2.2 l).trans (ib.2.1 h)
        have lo : f (i+1) b ≤ f i b := by
          rw [move i h b l]
          unfold mix
          linarith only [mul_nonneg (sub_nonneg.mpr (hp i h b l).2) (sub_nonneg.mpr d)]
        have hi : f i b ≤ f i (b+1) := by
          rw [move i h b l]
          unfold mix
          linarith only [mul_nonneg (hp i h b l).1 (sub_nonneg.mpr d)]
        exact ⟨⟨(ih b l.le).1.1.trans lo,hi.trans ib.1.2⟩,fun _ => lo,fun _ => hi⟩
  exact ⟨side,top,move,fun i hi b hb =>
    ⟨(all i hi.le b hb.le).2.1 hi,(all i hi.le b hb.le).2.2 hb⟩,
    fun i hi b hb => (all i hi b hb).1⟩

namespace Plan
variable (g : Plan K M p y)

include g
theorem branches (hi : i < K) (hb : b < M) :
    takes y i b = visits y i b * p i b ∧ skips y i b = visits y i b * (1-p i b) := by
  unfold takes skips visits
  rw [g.move i hi b hb]
  unfold mix
  constructor <;> ring

theorem mass (hi : i < K) (hb : b < M) :
    0 ≤ skips y i b ∧ 0 ≤ takes y i b ∧ 0 ≤ visits y i b := by
  obtain ⟨l,u⟩ := g.inc i hi b hb
  exact ⟨sub_nonneg.mpr l,sub_nonneg.mpr u,sub_nonneg.mpr (l.trans u)⟩

theorem empty (b : ℕ) : takes y K b = 0 := by simp [takes,g.side]

theorem first (hi : i < K) :
    skips y i M = if i+1=K then 1 else 0 := by
  rw [skips,g.top _ hi]
  split
  · rename_i h;rw [h,g.side,sub_zero]
  rw [g.top _ (by omega),sub_self]

end Plan

theorem incoming (y : Field) (i b : ℕ) :
    visits y i b = takes y (i+1) b + skips y i (b+1) := by
  unfold visits takes skips
  ring

#print axioms ordered
#print axioms Plan.branches
end
end Prophet58.Race
