import FifteenBands

/-! Short row certificates for the two geometric obstructions.
At remainder three, two four-row covers each contain a three-row
cover for all vertical tiles. At remainder five with no complete
block, the five vertical tiles must all meet a common row. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open Finset Progression

variable {g q k : ℕ}

theorem exclude_three (total : k+9*q+3=12*g) :
    ¬RealSplit (15*g) 13 3 5 k (10*q+3) := by
  intro p
  obtain ⟨C,D,x,y,f⟩ := bands p
  have h₁ := cover f.hr [2,4,7,10] 1 (by decide)
  have h₂ := cover f.hr [2,5,8,10] 1 (by decide)
  have v₁ := cover f.vr [2,7,10] 1 (by decide)
  have v₂ := cover f.vr [2,5,10] 1 (by decide)
  have pair := cover f.vr [4,8] 1 (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,one_mul,f.first,f.second] at h₁ h₂ v₁ v₂ pair
  have r₂ := f.rows 2
  have r₄ := f.rows 4
  have r₅ := f.rows 5
  have r₇ := f.rows 7
  have r₈ := f.rows 8
  have r₁₀ := f.rows 10
  have one : (live C y 3 2).card+(live C y 3 7).card+(live C y 3 10).card≤9*g-6*q-2 := by
    omega
  have two : (live C y 3 2).card+(live C y 3 5).card+(live C y 3 10).card≤9*g-6*q-2 := by
    omega
  have a : (live D y 5 4).card≤5*q+1 := by omega
  have b : (live D y 5 8).card≤5*q+1 := by omega
  omega

private theorem tighten {h v : ℕ} (old : h*5+v*3≤15*g) (lt : v≤4) :
    3*h+2*v≤9*g := by
  rcases (show v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 by omega) with e|e|e|e|e <;> omega

private theorem common {ι : Type} {C D : Finset ι} {x y : ι → ℕ}
    (f : Bands (15*g) k 5 C D x y) (total : k+5=12*g) :
    ∃ t, (live D y 5 t).card=5 := by
  apply Classical.byContradiction
  intro bad
  have slim (t : ℕ) : 3*(live C y 3 t).card+2*(live D y 5 t).card≤9*g := by
    apply tighten (f.rows t)
    have cap := (card_le_card (live_sub D y 5 t)).trans_eq f.second
    have ne : (live D y 5 t).card≠5 := fun e => bad ⟨t,e⟩
    omega
  have h₁ := cover f.hr [1,4,7,10] 1 (by decide)
  have h₂ := cover f.hr [2,5,8,11] 1 (by decide)
  have v := cover f.vr [1,4,7,10,2,5,8,11] 3 (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,one_mul,f.first,f.second] at h₁ h₂ v
  have a : (live D y 5 1).card+(live D y 5 4).card+(live D y 5 7).card+
      (live D y 5 10).card≤7 := by
    have r₁ := slim 1
    have r₄ := slim 4
    have r₇ := slim 7
    have r₁₀ := slim 10
    omega
  have b : (live D y 5 2).card+(live D y 5 5).card+(live D y 5 8).card+
      (live D y 5 11).card≤7 := by
    have r₂ := slim 2
    have r₅ := slim 5
    have r₈ := slim 8
    have r₁₁ := slim 11
    omega
  omega

/-- The common row makes the five vertical projections disjoint.
A column meeting a vertical tile can then contain at most two
horizontal tiles, while every other column has capacity four. -/
theorem exclude_five (total : k+5=12*g) : ¬RealSplit (15*g) 13 3 5 k 5 := by
  intro p
  obtain ⟨C,D,x,y,f⟩ := bands p
  obtain ⟨t,all⟩ := common f total
  have each (z : ℕ) : (live C x 5 z).card+(live D x 3 z).card*2≤4 := by
    have one := f.distinct t all z
    have old := f.cols z
    omega
  have h : (∑ z ∈ range (15*g), ((live C x 5 z).card+(live D x 3 z).card*2))≤
      ∑ _z ∈ range (15*g), 4 := sum_le_sum fun z _ => each z
  rw [sum_add_distrib,← sum_mul,mass f.hc,mass f.vc,sum_const,smul_eq_mul,card_range,
    f.first,f.second] at h
  omega

#print axioms exclude_three
#print axioms exclude_five
end PalletLoading.Support.Sampling.Profile.Fifteen
