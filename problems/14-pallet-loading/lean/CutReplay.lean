import CutPattern
import FiveBlockFamily
import Mathlib.Tactic.NormNum

/-! Real cuts with fractional boundaries, a collapsed edge, and a chain
whose proper gap is the 43 by 26 example. -/
namespace PalletLoading.Cuts.Replay
open Chains

/-- Side length 14, thresholds 3.5 and 10.5 on each axis. All five
children have positive area and each holds one tile. -/
theorem fractional : Pattern 7 false (14:ℝ) 14 5 := by
  have h := Pattern.five_cut (b:=7) (extra:=false) (x:=7/2) (a:=21/2)
    (t:=7/2) (c:=21/2) (W:=14) (H:=14)
    (.single (Or.inl (by norm_num))) (.single (Or.inr (by norm_num)))
    (.single (Or.inr (by norm_num))) (.single (Or.inl (by norm_num)))
    (.single (Or.inl (by norm_num)))
  exact h.2.2.2.2.2.2

/-- The left edge at one half collapses onto zero under global flooring. -/
theorem collapsed : Pattern 7 false (11:ℝ) 14 4 := by
  have h := Pattern.five_cut (b:=7) (extra:=false) (x:=1/2) (a:=15/2)
    (t:=7/2) (c:=21/2) (W:=11) (H:=14)
    (.empty (by norm_num) (by norm_num)) (.single (Or.inr (by norm_num)))
    (.single (Or.inr (by norm_num))) (.single (Or.inl (by norm_num)))
    (.single (Or.inl (by norm_num)))
  exact h.2.2.2.2.2.2

example : Pattern 7 false (11:ℕ) 14 4 :=
  Pattern.round (by simpa using collapsed)

example : Pattern 7 false (14:ℕ) 11 4 :=
  Pattern.round (by simpa using collapsed.transpose)

private def two (x y : ℕ) (i : Fin 2) := if i.val=0 then x else y

private theorem inc {x y : ℕ} (h : x≤y) : Monotone (two x y) := by
  intro i j e
  change i.val≤j.val at e
  unfold two
  split_ifs <;> omega

/-- The central grids are 14 by 33. The signed gap measures 43 by 26. -/
def outer : Layout 71 40 1 where
  p := two 0 57
  q := two 14 71
  z := two 0 7
  w := two 33 40
  p_zero := rfl
  z_zero := rfl
  q_last := rfl
  w_last := rfl
  pm := inc (by decide)
  qm := inc (by decide)
  zm := inc (by decide)
  wm := inc (by decide)
  pq := by decide
  zw := by decide
  sign := by decide

/-- The four surrounding grids contribute 82 tiles. The arbitrary
packing in their gap contributes 53, one above the recursive count. -/
theorem open_gap : ChainLeaf 7 71 40 135 := by
  have div : outer.Divisibility 3 7 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  refine ChainLeaf.make outer (Or.inl div) (fun _ => 53) ?_ (by decide) ?_
  · intro i
    rw [show i=0 from Subsingleton.elim _ _]
    exact (FiveBlockFamily.exact_count (b:=7) (d:=2) (J:=2) (r:=5)
      rfl (by decide) (by decide) (by decide) (by decide) 53).mpr (by decide)
  · simp only [Fin.sum_univ_one]
    decide

theorem large : Pattern 7 true (71:ℝ) 40 135 := by
  simpa using (Pattern.chain (R:=ℝ) (extra:=true) rfl open_gap)

example : Pattern 7 true (40:ℝ) 71 135 := large.transpose
example : Pattern 7 true (71:ℝ) 40 47 := large.restrict (by decide)
example : RealPacks 71 40 3 7 135 := open_gap.sound ⟨by decide,by decide⟩

#print axioms fractional
#print axioms collapsed
#print axioms open_gap
#print axioms large
end PalletLoading.Cuts.Replay
