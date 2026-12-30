import StairSeries

/-! For a four-record witness, it suffices to compare the two
indices. The step in horizontal position is no larger than the
width of one moving horizontal grid. -/

namespace PalletLoading.Support.Sampling.Profile.Runs.Series
open Stairs AxisChange

variable {d g q e s t c n : ℕ}

private theorem no_clash (p : Plan d g s t c) (i j : Fin 4) (lt : i<j) :
    ¬Clash (short d g) (long d g) (grids d g s t c i) (grids d g s t c j) := by
  rintro ⟨x,y,hx,hy,l,r,b,z⟩
  have step : (s:ℤ)*short d g≤(t:ℤ)*long d g := by exact_mod_cast p.stepWidth
  have a : (0:ℤ)≤short d g := by positivity
  have h : (0:ℤ)≤long d g := by positivity
  have v : (0:ℤ)≤(s:ℤ)*short d g := by positivity
  have w : (0:ℤ)≤(t:ℤ)*long d g := by positivity
  fin_cases i <;> fin_cases j <;> try (revert lt; decide)
  all_goals simp [ValidIndex,Run.last,grids,Run.right,Run.top,Run.width,Run.high,
    Run.bottom,Form.eval,size] at hx hy l r b z
  · rcases le_or_gt x y with le|gt
    · linarith only [b,mul_le_mul_of_nonneg_right le h]
    · linarith only [r,mul_le_mul_of_nonneg_right (show y+1≤x by omega) v]
  · rcases le_or_gt x y with le|gt
    · linarith only [l,mul_le_mul_of_nonneg_right le v]
    · linarith only [z,mul_le_mul_of_nonneg_right (show y+1≤x by omega) h]
  · linarith only [l,mul_le_mul_of_nonneg_right (show x≤(d:ℤ) by omega) v]
  · rcases le_or_gt x y with le|gt
    · linarith only [l,mul_le_mul_of_nonneg_right le v,step]
    · linarith only [z,mul_le_mul_of_nonneg_right (show y+1≤x by omega) h,a]
  · linarith only [l,mul_le_mul_of_nonneg_right (show x+1≤(d:ℤ) by omega) v,w]
  · linarith only [l]

theorem Plan.clear (p : Plan d g s t c) (i j : Fin 4) (ne : i≠j) :
    collide (short d g) (long d g) (grids d g s t c i) (grids d g s t c j)=false := by
  have yes := collide_iff (Scale.hb _ _) (p.good i) (p.good j)
  cases eq : collide (short d g) (long d g) (grids d g s t c i) (grids d g s t c j)
  · rfl
  · exfalso
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact no_clash p i j lt (yes.mp eq)
    · obtain ⟨x,y,hx,hy,l,r,b,z⟩ := yes.mp eq
      exact no_clash p j i gt ⟨y,x,hy,hx,r,l,z,b⟩

theorem Plan.accepted (p : Plan d g s t c) :
    check (width d g) (board d g) (short d g) (long d g)
      ((d+2)*c+(d+1)*t) (d*((d+1)*s)) (grids d g s t c)=true := by
  rw [check,decide_eq_true_eq]
  refine ⟨Scale.ha _ _,Scale.hb _ _,p.good,p.clear,?_,?_⟩
  all_goals simp [Fin.sum_univ_succ,grids,Run.twice]
  all_goals ring

theorem four (p : Parameters d g q e) (eq : q=e+(d+1)*n) :
    ∃ R : Fin 4 → Run, (∀ i, Run.Bounded (width d g) (board d g) (R i)) ∧
      Sharp d g q e R ∧ (∑ i, (R i).times)=3*d+2 := by
  have P := plan p eq
  refine ⟨_,P.bounded,?_,number _ _ _ _ _⟩
  have h : (d+1)*(e+(d-1)*n)=(d-1)*q+2*e := by
    rw [eq]
    linarith only [congrArg (fun x => x*e) p.toScale.step]
  have v : (d+1)*(e+d*n)=Stairs.peak d q e := by unfold Stairs.peak; rw [eq]; ring
  have done := P.accepted
  rw [h,v,← add_assoc] at done
  exact done

#print axioms Plan.clear
#print axioms Plan.accepted
#print axioms four
end PalletLoading.Support.Sampling.Profile.Runs.Series
