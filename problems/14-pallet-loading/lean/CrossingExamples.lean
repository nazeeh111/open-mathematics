import GraphRank
import ClippedOrder

/-! Concrete valid and invalid configurations, including a switch on each
upper endpoint. The long-gap example distinguishes d from d+1. -/
namespace PalletLoading.ForcedExamples
open PalletLoading.ForcedCrossing PalletLoading.ClippedOrder

def cell (x : ℕ) : Span := ⟨x,x+1⟩
def row : Run := ⟨2,fun i => i+2,fun i => ⟨cell (3*i), cell (i+2)⟩,true⟩
def col : Run := ⟨2,fun i => i+2,fun i => ⟨cell (i+2),cell (6-3*i)⟩,false⟩
def special (b : Box) : Prop := b.x.lo ≠ 3 ∨ b.y.lo ≠ 3

theorem vr : Valid row true special := by
  constructor <;> intros <;>
    simp [row, Run.across,Run.along,Run.inner,Run.slot,Span.good,Span.within,cell,special] at * <;>
    omega

theorem vq : Valid col false special := by
  constructor <;> intros <;>
    simp [col, Run.across,Run.along,Run.inner,Run.slot,Span.good,Span.within,cell,special] at * <;>
    omega

theorem coherent : Compatible row col := by
  intro i j hi hj x y hx hy
  change i ≤ 2 at hi
  change j ≤ 2 at hj
  change j+2 ≤ x ∧ x < j+1+2 at hx
  change i+2 ≤ y ∧ y < i+1+2 at hy
  have ex : x = j+2 := by omega
  have ey : y = i+2 := by omega
  subst x
  subst y
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> decide

theorem positive : Safe row col := by
  intro i j hi hj _
  change i < 2 at hi
  change j < 2 at hj
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide

theorem blocked : Blocked row col := by
  intro i j h
  have ri : 0 < i ∧ i < 2 := h.1
  have cj : 0 < j ∧ j < 2 := h.2.1
  have x : i = 1 := by omega
  have y : j = 1 := by omega
  subst i
  subst j
  decide

theorem unique_central : ∃! ij : ℕ × ℕ, Shared row col ij.1 ij.2 :=
  (forced_unique_iff vr vq coherent positive blocked).mp (by decide)

-- The row's first retained projection is [0,1). Its hidden box is now
-- [1,2), entirely left of the column body. The analogous column entry
-- is above the row body. Both switches occur at the upper endpoints.
def badRow : Run :=
  ⟨2,fun i => i+2,fun i => ⟨cell (if i=1 then 1 else 3*i),cell (i+2)⟩,true⟩
def badCol : Run :=
  ⟨2,fun i => i+2,fun i => ⟨cell (i+2),cell (if i=1 then 5 else 6-3*i)⟩,false⟩

#guard decide (Candidate badRow badCol)
#guard jump badRow true 1 4 == -1
#guard jump badCol false 1 4 == 1
example : Four badRow 1 4 4 := by unfold Four Distinct; decide
example : ¬ Safe badRow badCol := by
  intro h
  have test := h 1 1 (by decide) (by decide) (by unfold Four Distinct; decide)
  exact (by decide : ¬ 0 ≤ jump badRow true 1 4 * jump badCol false 1 4) test

#eval (decide (Candidate row col),jump badRow true 1 4 * jump badCol false 1 4)
#guard (clip 0 1 == clip 0 2) && (clip 1 1 != clip 1 2)
#guard carry 6 1 == 1
#guard carry 3 3 == 0
#eval (clip 1 (2^200),carry 6 1,carry 3 3)

#print axioms unique_central
end PalletLoading.ForcedExamples
