import FifteenGrid
import Mathlib.Tactic.SplitIfs

/-! Test a list of strict linear inequalities in one integer variable
by tightening its interval. The index interval is never enumerated. -/

namespace PalletLoading.Support.Sampling.Profile.Runs

structure Form where
  c : ℤ
  slope : ℤ

def Form.eval (f : Form) (x : ℤ) := f.c+x*f.slope

def Form.sub (f g : Form) : Form := ⟨f.c-g.c,f.slope-g.slope⟩
def Form.comp (f g : Form) : Form := ⟨f.c+g.c*f.slope,g.slope*f.slope⟩

theorem Form.sub_eval (f g : Form) (t : ℤ) :
    (f.sub g).eval t=f.eval t-g.eval t := by
  unfold Form.sub Form.eval
  dsimp only
  ring

theorem Form.comp_eval (f g : Form) (t : ℤ) :
    (f.comp g).eval t=f.eval (g.eval t) := by
  unfold Form.comp Form.eval
  dsimp only
  ring

/-- Both interval endpoints are inclusive. -/
def possible (lo hi : ℤ) : List Form → Bool
  | [] => decide (lo≤hi)
  | f::rest =>
    if 0<f.slope then
      possible (max lo ((-f.c)/f.slope+1)) hi rest
    else if f.slope<0 then
      possible lo (min hi ((f.c-1)/(-f.slope))) rest
    else decide (0<f.c) && possible lo hi rest

theorem possible_iff (lo hi : ℤ) (forms : List Form) :
    possible lo hi forms=true ↔
      ∃ x, lo≤x ∧ x≤hi ∧ ∀ f ∈ forms, 0<f.eval x := by
  induction forms generalizing lo hi with
  | nil =>
    simp only [possible,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨lo,le_rfl,h,by simp⟩
    · exact fun ⟨_,a,b,_⟩ => a.trans b
  | cons f rest ih =>
    rw [possible]
    simp only [List.forall_mem_cons]
    split
    · rename_i pos
      rw [ih]
      have rule (x : ℤ) : max lo ((-f.c)/f.slope+1)≤x ↔ lo≤x ∧ 0<f.eval x := by
        have eq : (-f.c)/f.slope<x ↔ -f.c<x*f.slope := Int.ediv_lt_iff_lt_mul pos
        unfold Form.eval
        omega
      refine exists_congr fun x => ?_
      rw [rule]
      tauto
    split
    · rename_i neg
      rw [ih]
      have rule (x : ℤ) : x≤min hi ((f.c-1)/(-f.slope)) ↔ x≤hi ∧ 0<f.eval x := by
        rw [le_min_iff,Int.le_ediv_iff_mul_le (by omega : 0< -f.slope),mul_neg]
        unfold Form.eval
        omega
      refine exists_congr fun x => ?_
      rw [rule]
      tauto
    · have zero : f.slope=0 := by omega
      rw [Bool.and_eq_true,decide_eq_true_eq,ih]
      simp only [Form.eval,zero,mul_zero,add_zero]
      constructor
      · exact fun ⟨h,x,l,u,t⟩ => ⟨x,l,u,h,t⟩
      · exact fun ⟨x,l,u,h,t⟩ => ⟨h,x,l,u,t⟩

theorem Form.between {f g : Form} {x y z : ℤ} (lo : x≤y) (hi : y≤z)
    (first : f.eval x≤g.eval x) (last : f.eval z≤g.eval z) :
    f.eval y≤g.eval y := by
  unfold Form.eval at *
  rcases le_total f.slope g.slope with h|h
  · linarith only [first,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr lo)]
  · linarith only [last,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi)]

#print axioms possible_iff
#print axioms Form.between
end PalletLoading.Support.Sampling.Profile.Runs
