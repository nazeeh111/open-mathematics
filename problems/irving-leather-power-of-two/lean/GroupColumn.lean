import GroupCell

/-! The two pairing patterns on four men’s groups, with all estimates over ℚ. -/

namespace IrvingLeather.Groups
set_option maxHeartbeats 2800000

def outer (a c d e : ℚ) := (a-c)^2 + (d-e)^2
def inner (a c d e : ℚ) := (a-d)^2 + (c-e)^2
def expense (a c d e : ℚ) := 1-a*c*d*e

lemma pure_le (x : ℚ) : pure x ≤ ell x := le_max_left _ _

lemma cross (a c d e : Cell) :
    (a.x*c.x - d.x*e.x)^2/2 ≤ inner a.x c.x d.x e.x := by
  unfold inner
  have h₁ := mul_nonneg (sq_nonneg (a.x-d.x)) (pos_z c)
  have h₂ := mul_nonneg (sq_nonneg (c.x-e.x)) (pos_z d)
  unfold z at h₁ h₂
  linarith only [h₁,h₂,sq_nonneg (c.x*(a.x-d.x)-d.x*(c.x-e.x))]

lemma pair_le (a c : Cell) (h : a.x ≤ c.x) :
    (a.x^2-c.x^2)^2/4 - 3/5*(a.x-c.x)^2 ≤ ell a.x - pure a.x := by
  have h₁ : 0 ≤ (1+a.x)^2 - (c.x+a.x)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr c.hi)
      (show 0 ≤ 1+c.x+2*a.x by linarith only [a.lo,c.lo])]
  have h₂ : 0 ≤ (1-a.x)^2 - (a.x-c.x)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr c.hi)
      (show 0 ≤ 1+c.x-2*a.x by linarith only [a.hi,h])]
  have h₃ := mul_nonneg (sq_nonneg (a.x-c.x)) h₁
  rcases le_total ((1+a.x)^2/4) (3/5) with e|e
  · linarith only [h₃,pure_le a.x,
      mul_nonneg (sq_nonneg (a.x-c.x)) (sub_nonneg.mpr e)]
  · have bound : 1-a.x-11/10*(1-a.x)^2 ≤ ell a.x := le_max_right _ _
    unfold pure
    linarith only [h₃,bound,mul_nonneg h₂ (sub_nonneg.mpr e)]

lemma pair_bound (a c : Cell) :
    (a.x^2-c.x^2)^2/4 + pure a.x + pure c.x ≤
      3/5*(a.x-c.x)^2 + ell a.x + ell c.x := by
  rcases le_total a.x c.x with h|h
  · linarith only [pair_le a c h,pure_le c.x]
  · linarith only [pair_le c a h,pure_le a.x]

lemma pair_unit (a c : Cell) : (a.x^2-c.x^2)^2/4 ≤ (a.x-c.x)^2 := by
  have h : 0 ≤ 4 - (a.x+c.x)^2 := by
    linarith only [mul_nonneg
      (show 0 ≤ 2-a.x-c.x by linarith only [a.hi,c.hi])
      (show 0 ≤ 2+a.x+c.x by linarith only [a.lo,c.lo])]
  linarith only [mul_nonneg h (sq_nonneg (a.x-c.x))]

lemma split_expense (a c d e : ℚ) :
    expense a c d e = (a^2-c^2)^2/4 + (d^2-e^2)^2/4 +
      (a*c-d*e)^2/2 + pure a + pure c + pure d + pure e := by
  unfold expense pure
  ring

theorem column (a c d e : Cell) :
    expense a.x c.x d.x e.x ≤
      3/5*outer a.x c.x d.x e.x + inner a.x c.x d.x e.x +
      ell a.x + ell c.x + ell d.x + ell e.x := by
  rw [split_expense]
  unfold outer
  linarith only [cross a c d e,pair_bound a c,pair_bound d e]

theorem unit_column (a c d e : Cell) :
    expense a.x c.x d.x e.x ≤
      outer a.x c.x d.x e.x + inner a.x c.x d.x e.x +
      pure a.x + pure c.x + pure d.x + pure e.x := by
  rw [split_expense]
  unfold outer
  linarith only [cross a c d e,pair_unit a c,pair_unit d e]

def sparseColumn (a c d e : ℚ) :=
  expense a c d e ≤ outer a c d e + inner a c d e +
    sparse a + sparse c + sparse d + sparse e

theorem sparse_column (a c d e : ℚ)
    (h : (a=1 ∧ c=1) ∨ (a=1 ∧ d=1) ∨ (a=1 ∧ e=1) ∨
         (c=1 ∧ d=1) ∨ (c=1 ∧ e=1) ∨ (d=1 ∧ e=1)) :
    sparseColumn a c d e := by
  unfold sparseColumn expense outer inner sparse
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · linarith only [sq_nonneg (d-e)]
  · linarith only [sq_nonneg (c-e)]
  · linarith only [sq_nonneg (2-c-d)]
  · linarith only [sq_nonneg (2-a-e)]
  · linarith only [sq_nonneg (a-d)]
  · linarith only [sq_nonneg (a-c)]

#print axioms column
#print axioms unit_column
#print axioms sparse_column
end IrvingLeather.Groups
