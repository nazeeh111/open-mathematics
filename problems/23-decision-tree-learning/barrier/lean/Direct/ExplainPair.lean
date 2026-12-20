import Direct.ExplainReuse

/-! Discrepancies give progress even for a very sparse raw slice. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

variable {I J K : Type} [Fintype I] [DecidableEq I] [Field K]
  {p : Finset I → Finset J → K} {S X Y : Finset I} {Z : Finset J}
  {d : ℕ}

/-- Every observed disagreement saves at least one raw variable. -/
theorem pair_one (a : Depth I) (d : ℕ) (h : diff p S Z X ≠ diff p S Z Y) :
    pair a p Z (remain p) d S X Y ≤ remain p S - 1 := by
  simp only [pair,dif_neg h]
  exact (no_loss _ _ _ _ _ _).trans (Move_dec (pick a p S Z X Y h))

/-- A second, simultaneous estimate uses the retained point after the
first step. Its advantage is greatest on slices with rare disagreement. -/
theorem pair_many (a : Depth I) (h : diff p S Z X ≠ diff p S Z Y)
    {k : ℕ} (enough : k ≤ d) :
    pair a p Z (remain p) d S X Y ≤ remain p S -
      ((k:ℚ)+1) * (1 - 2^(k+1) * disagree p S Z) := by
  simp only [pair,dif_neg h]
  let v := pick a p S Z X Y h
  apply le_trans (reuse a v.hit enough)
  have mul := mul_le_mul_of_nonneg_left (change_disagree (p := p) v.fresh Z)
    (show 0 ≤ (k:ℚ)*2^k by positivity)
  have nn := mul_nonneg (show 0 ≤ (2:ℚ)^k by positivity) (disagree_pos p S Z)
  rw [pow_succ]
  linarith only [mul,Move_dec v,nn]

theorem slice_bound (a : Depth I) {c : ℚ}
    (good : ∀ X Y, diff p S Z X ≠ diff p S Z Y →
      pair a p Z (remain p) d S X Y ≤ remain p S - c) :
    slice a p Z (remain p) d S ≤ remain p S - c * disagree p S Z := by
  rw [disagree, ← mean_scale, ← mean_const (I := I) (remain p S), ← mean_sub]
  apply mean_mono
  intro Y
  rw [prob,← mean_scale,← mean_const (I := I) (remain p S),← mean_sub]
  apply mean_mono
  intro X
  by_cases e : diff p S Z X = diff p S Z Y
  · simp [pair,e,ind]
  simpa [ind,e] using good X Y e

theorem slice_one (a : Depth I) (p : Finset I → Finset J → K)
    (Z : Finset J) (d : ℕ) (S : Finset I) :
    slice a p Z (remain p) d S ≤ remain p S - disagree p S Z := by
  simpa only [one_mul] using slice_bound (p := p) (Z := Z) (S := S) (d := d)
    (c := 1) a (fun _ _ => pair_one a d)

end Walk

end Direct.Explain
