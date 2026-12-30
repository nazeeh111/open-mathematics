import StairParameters
import StairChart
import StairReal

/-! The unmarked rows are full, so the number of vertical tiles
there is a multiple of d. Summing their capacities forces e≤q. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset Progression

variable {d g q e K : ℕ}
variable {ι : Type} {S T : Finset ι} {B : ι → Band}

private theorem multiples (p : Parameters d g q e) {h v : ℕ}
    (full : d*h+(d-1)*v=columns d g) (small : v<peak d q e) : v≤d*q := by
  have eq : d*(h+v)=d*((d-1)*g)+v := by
    unfold columns at full
    linarith only [full,congrArg (fun z => z*v) p.toScale.step]
  have cap : h+v≤(d-1)*g+q := by
    apply le_of_not_gt
    intro bad
    have huge := Nat.mul_le_mul_left d bad
    rw [Nat.mul_succ,mul_add d ((d-1)*g),eq] at huge
    unfold peak at small
    have := p.smallStep
    omega
  have bound := Nat.mul_le_mul_left d cap
  rw [eq,mul_add d ((d-1)*g)] at bound
  omega

theorem Parameters.limit (p : Parameters d g q e)
    (f : Trace (columns d g) d d (d-1) (horizontal d g q e) (vertical d q e) S T B) :
    e≤q := by
  obtain ⟨on,off⟩ := p.threshold.pattern f
  let U := range (height d) \ marks d
  have size : U.card=d*(d+1) := by
    rw [show U=range (height d) \ marks d from rfl,card_sdiff (marks_sub d),
      card_range,mark_card,show height d=d*(d+1)+d by unfold height; ring,
      Nat.add_sub_cancel]
  have cap (i) (hi : i ∈ U) : active T B (d+1) i≤d*q := by
    obtain ⟨mem,no⟩ := mem_sdiff.mp hi
    have full := f.full p.threshold.sum (fun z hz => (on z hz).1) mem no
    exact multiples p full (off i mem no).2
  have sum : (∑ t ∈ U, active T B (d+1) t)≤∑ _t ∈ U, d*q := sum_le_sum cap
  rw [sum_const,smul_eq_mul,size] at sum
  have eq : (∑ t ∈ U, active T B (d+1) t)+(∑ t ∈ marks d, active T B (d+1) t)=
      ∑ t ∈ range (height d), active T B (d+1) t := sum_sdiff (marks_sub d)
  rw [f.marked,area_total f.insideV f.ver] at eq
  have bound : d*(d*e)≤d*(d*q) := by
    unfold vertical peak at eq
    linarith only [sum,eq]
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left bound p.toScale.hd) p.toScale.hd

theorem Parameters.frontier (p : Parameters d g q e)
    (f : RealSplit (width d g) (board d g) (short d g) (long d g) K (vertical d q e)) :
    K≤horizontal d g q e ∧ (K=horizontal d g q e → e≤q) := by
  obtain ⟨_,_,_,trace⟩ := trace_real (Scale.ha _ _) (Scale.hb _ _)
    p.toScale.left p.toScale.right f
  refine ⟨p.threshold.frontier trace,?_⟩
  intro eq
  subst K
  exact p.limit trace

theorem Parameters.lower (p : Parameters d g q e) (n : ℕ)
    (f : RealGrids (width d g) (board d g) (short d g) (long d g)
      (horizontal d g q e) (vertical d q e) n) : 3*d+2≤n := by
  obtain ⟨_,layout⟩ := grids_iff.mp f
  obtain ⟨_,_,_,pattern⟩ := trace (Scale.ha _ _) (Scale.hb _ _)
    p.toScale.left p.toScale.right layout
  exact p.threshold.minimum pattern

#print axioms Parameters.limit
#print axioms Parameters.frontier
#print axioms Parameters.lower
end PalletLoading.Support.Sampling.Profile.Stairs
