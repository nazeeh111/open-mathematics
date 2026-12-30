import SampleTable
import ThreeSquares

/-! Two sharp bounds using the same entries at several scales.
Each argument uses only a few rational ratios. -/

namespace PalletLoading.Support.Sampling
open Lines Grids

variable {W H u v k l : ℕ}

theorem Table.turn (h : Table W H u v k l) : Table H W u v l k := by
  obtain ⟨C,D,b,x,y⟩ := h
  refine ⟨D,C,?_,y,x⟩
  intro p q hp hq
  rw [add_comm,mul_comm]
  exact b q p hq hp

namespace Square

/-- With short side as unit, the two walls 46/3 and 63/4 force
the horizontal count to be at least 66 and divisible by three. -/
theorem short (t : k+l=141) (h : Table 109 109 7 12 k l) : 66≤k ∧ 3∣k := by
  obtain ⟨C,D,b,x,y⟩ := h
  have a := x 3 5 (by decide)
  have c := y 3 5 (by decide)
  have e := y 4 7 (by decide)
  rw [show wall 109 7 12 3 5 = 46 by decide] at a c
  rw [show wall 109 7 12 4 7 = 63 by decide] at e
  change k*5 ≤ 2*C 15+1*C 16 at a
  change l*5 ≤ 2*D 15+1*D 16 at c
  change l*7 ≤ 1*D 15+3*D 16 at e
  have f := b 15 15 (by decide) (by decide)
  have g := b 16 15 (by decide) (by decide)
  have i := b 15 16 (by decide) (by decide)
  have tight : 5*k = 3*C 15+15 := by omega
  omega

private theorem ordered (t : k+l=141) (le : k≤l)
    (h : Table 109 109 7 12 k l) (g : Table 109 109 12 7 l k) : False := by
  obtain ⟨lo,div⟩ := short t h
  obtain ⟨C,D,b,x,y⟩ := g
  have a := x 5 3 (by decide)
  have c := y 7 4 (by decide)
  rw [show wall 109 12 7 5 3 = 46 by decide] at a
  rw [show wall 109 12 7 7 4 = 63 by decide] at c
  change l*3 ≤ 4*C 9+1*C 10 at a
  change k*4 ≤ 7*D 9+0*D 10 at c
  have i := b 9 9 (by decide) (by decide)
  have j := b 10 9 (by decide) (by decide)
  rcases (show k=66 ∨ k=69 by omega) with e|e <;> omega

/-- No common split can pass the two sample tables. -/
theorem no_tables (t : k+l=141)
    (h : Table 109 109 7 12 k l) (g : Table 109 109 12 7 l k) : False := by
  rcases le_total k l with e|e
  · exact ordered t e h g
  · exact ordered ((add_comm l k).trans t) e h.turn g.turn

theorem no_141 : ¬RealPacks 109 109 7 12 141 := by
  intro p
  obtain ⟨_,_,t,_,h,g⟩ := tables (by decide) (by decide) p
  exact no_tables t h g

end Square

namespace Rectangle

/-- On the 214 by 116 board, one row scale of 8/5 competes with
two column scales, 2 and 3/2. Their common row counts exclude 101
and every count above 102. -/
theorem short (t : k+l=132) (h : Table 214 116 11 17 k l) : k≤100 ∨ k=102 := by
  obtain ⟨C,D,b,x,y⟩ := h
  have a := x 1 2 (by decide)
  have c := x 2 3 (by decide)
  have e := y 5 8 (by decide)
  rw [show wall 214 11 17 1 2 = 24 by decide] at a
  rw [show wall 214 11 17 2 3 = 38 by decide] at c
  rw [show wall 116 11 17 5 8 = 53 by decide] at e
  change k*2 ≤ 1*C 24+0*C 25 at a
  change k*3 ≤ 2*C 19+0*C 20 at c
  change l*8 ≤ 2*D 10+3*D 11 at e
  have f := b 24 10 (by decide) (by decide)
  have g := b 19 11 (by decide) (by decide)
  have bound : k≤102 := by omega
  by_cases h : k=101 <;> omega

/-- With long side as unit, just the column and row scales 2/3
and 5/8 suffice to exclude every remaining split. -/
theorem no_tables (t : k+l=132)
    (h : Table 214 116 11 17 k l) (g : Table 214 116 17 11 l k) : False := by
  have limit := short t h
  obtain ⟨C,D,b,x,y⟩ := g
  have a := x 3 2 (by decide)
  have c := y 8 5 (by decide)
  rw [show wall 214 17 11 3 2 = 38 by decide] at a
  rw [show wall 116 17 11 8 5 = 53 by decide] at c
  change l*2 ≤ 1*C 12+2*C 13 at a
  change k*5 ≤ 3*D 6+5*D 7 at c
  have e := b 12 6 (by decide) (by decide)
  have f := b 12 7 (by decide) (by decide)
  have i := b 13 6 (by decide) (by decide)
  have j := b 13 7 (by decide) (by decide)
  have left : 8*C 12+5*k≤636 := by omega
  have right : 8*C 13+5*k≤689 := by omega
  rcases (show k=98 ∨ k=99 ∨ k=100 ∨ k=102 by omega) with h|h|h|h <;> omega

theorem no_132 : ¬RealPacks 214 116 11 17 132 := by
  intro p
  obtain ⟨_,_,t,_,h,g⟩ := tables (by decide) (by decide) p
  exact no_tables t h g

/-- The two strips at the bottom contain 12 and 19 tiles.
The upper two grids contain 20 and 80. -/
def layout : List Box :=
  [⟨0,0,204,11⟩,⟨0,11,209,17⟩,⟨0,28,44,85⟩,⟨44,28,170,88⟩]

theorem four_grids : Cert 214 116 11 17 4 (131*(11*17)) := by
  apply Samples.list_cert layout
  · simp [layout,Aligned]
  · simp [layout,Within]
  · simp [layout,List.pairwise_cons,Apart]

theorem exact_count (n : ℕ) : RealPacks 214 116 11 17 n ↔ n≤131 := by
  refine ⟨?_,Samples.restrict (four_grids.sound (by decide) (by decide))⟩
  intro h
  by_contra big
  exact no_132 (Samples.restrict h (by omega))

end Rectangle

#print axioms Table.turn
#print axioms Square.short
#print axioms Square.no_tables
#print axioms Square.no_141
#print axioms Rectangle.short
#print axioms Rectangle.no_tables
#print axioms Rectangle.no_132
#print axioms Rectangle.four_grids
#print axioms Rectangle.exact_count
end PalletLoading.Support.Sampling
