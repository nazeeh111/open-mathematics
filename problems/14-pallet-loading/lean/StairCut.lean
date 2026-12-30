import StairRegular
import StairFrontier

/-! The exact split cannot come from full cuts. In the case e=1,
a simple three-part dissection realizes one fewer horizontal tile. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset Fifteen

variable {d g q e K : ℕ}

theorem Parameters.no_cut (p : Parameters d g q e) :
    ¬Guillotine (width d g) (board d g) (short d g) (long d g)
      (horizontal d g q e) (vertical d q e) := by
  intro pack
  obtain ⟨P,regular⟩ := Rack.of_tree p.large (p.toScale.cuts.mp pack)
  have f := P.trace
  obtain ⟨on,cap⟩ := p.threshold.rows f le_rfl
  have marked (t : ℕ) (ht : t ∈ marks d) : P.cost t+e=columns d g := by
    have eq := le_antisymm (cap t (marks_sub d ht)) (on t ht).2
    rw [Rack.cost,(on t ht).1,eq]
    exact p.weight
  have other (t : ℕ) (ht : t<height d) (off : t ∉ marks d) : P.cost t=columns d g :=
    f.full p.threshold.sum (fun i hi => (on i hi).1) (mem_range.mpr ht) off
  have near (t : ℕ) (ht : t<height d) : columns d g<P.cost t+(d-1) := by
    have := p.smallStep
    by_cases h : t ∈ marks d
    · have cost := marked t h
      omega
    · rw [other t ht h]
      omega
  have hit : tick d 0 ∈ marks d := mem_image_of_mem _ (mem_range.mpr p.toScale.hd)
  have empty := regular rfl other near _ (mem_range.mp (marks_sub d hit))
  have notEmpty := marked _ hit
  have := p.pos
  omega

private theorem horizontal_grid (d x y : ℕ) :
    Tree d d (d-1) (d+1) (x*d) (y*d) (x*y) 0 := by
  simpa [mul_comm y x] using
    ((Tree.hor (a:=d) (b:=d) (c:=d-1) (d:=d+1)).across x).up y

private theorem mixed (d x y : ℕ) (fit : y*(d-1)≤x*d) :
    Tree d d (d-1) (d+1) (x*d) (height d) x (y*d) := by
  have v : Tree d d (d-1) (d+1) (x*d) (d*(d+1)) 0 (y*d) := by
    have grid : Tree d d (d-1) (d+1) (y*(d-1)) (d*(d+1)) 0 (y*d) := by
      simpa [mul_comm d y] using
        ((Tree.ver (a:=d) (b:=d) (c:=d-1) (d:=d+1)).across y).up d
    exact grid.pad fit le_rfl
  have h := (horizontal_grid d x 1).above v
  rw [show 1*d+d*(d+1)=height d by unfold height; ring,mul_one,add_zero,zero_add] at h
  exact h

private theorem one_less (p : Parameters d g q 1) :
    Tree d d (d-1) (d+1) (columns d g) (height d)
      (horizontal d g q 1-1) (vertical d q 1) := by
  let c := fixedCols d g q 1
  have first := (mixed d (d-1) d (by rw [mul_comm])).across q
  have middle := mixed d 1 1 (by simp)
  have last := horizontal_grid d c (d+2)
  rw [show (d+2)*d=height d by unfold height; ring] at last
  have w : q*((d-1)*d)+1*d+c*d=columns d g := by
    unfold columns c
    linarith only [congrArg (fun x => x*d) p.sum]
  have h : q*(d-1)+1+c*(d+2)=horizontal d g q 1-1 := by
    have total : q*(d-1)+1+c*(d+2)+1=horizontal d g q 1 := by
      unfold horizontal c
      ring
    omega
  have v : q*(d*d)+1*d+0=vertical d q 1 := by unfold vertical peak; ring
  have plan := (first.beside middle).beside last
  rwa [w,h,v] at plan

theorem Parameters.cut_one (p : Parameters d g q 1) :
    Guillotine (width d g) (board d g) (short d g) (long d g) K (vertical d q 1) ↔
    K<horizontal d g q 1 := by
  constructor
  · intro z
    have h := (p.frontier z.sound).1
    exact lt_of_le_of_ne h (fun e => p.no_cut (e ▸ z))
  · intro h
    have f := p.toScale.cuts.mpr (one_less p)
    exact guillotine_iff.mpr ((guillotine_iff.mp f).keep (by omega) le_rfl)

#print axioms Parameters.no_cut
#print axioms Parameters.cut_one
end PalletLoading.Support.Sampling.Profile.Stairs
