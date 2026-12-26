import Prophet58.MarginDimensions

/-! Kernel arithmetic, grouped in intervals of 4096 rejection budgets. -/
namespace Prophet58.Margin

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

private theorem block0 : subtotal 12 0 = 45045016 := by decide +kernel
private theorem block1 : subtotal 12 1 = 18170279 := by decide +kernel
private theorem block2 : subtotal 12 2 = 13609900 := by decide +kernel
private theorem block3 : subtotal 12 3 = 12406542 := by decide +kernel
private theorem block4 : subtotal 12 4 = 11837388 := by decide +kernel
private theorem block5 : subtotal 12 5 = 11504302 := by decide +kernel
private theorem block6 : subtotal 12 6 = 11285333 := by decide +kernel
private theorem block7 : subtotal 12 7 = 11130333 := by decide +kernel
private theorem block8 : subtotal 12 8 = 11014832 := by decide +kernel
private theorem block9 : subtotal 12 9 = 10925371 := by decide +kernel
private theorem block10 : subtotal 12 10 = 10854106 := by decide +kernel
private theorem block11 : subtotal 12 11 = 10795935 := by decide +kernel
private theorem block12 : subtotal 12 12 = 10747533 := by decide +kernel
private theorem block13 : subtotal 12 13 = 10706726 := by decide +kernel
private theorem block14 : subtotal 12 14 = 10671747 := by decide +kernel
private theorem block15 : subtotal 12 15 = 10641461 := by decide +kernel
private theorem block16 : subtotal 12 16 = 10615054 := by decide +kernel
private theorem block17 : subtotal 12 17 = 10591691 := by decide +kernel
private theorem block18 : subtotal 12 18 = 10571100 := by decide +kernel
private theorem block19 : subtotal 12 19 = 10552428 := by decide +kernel
private theorem block20 : subtotal 12 20 = 10535909 := by decide +kernel
private theorem block21 : subtotal 12 21 = 10520767 := by decide +kernel
private theorem block22 : subtotal 12 22 = 10507203 := by decide +kernel
private theorem block23 : subtotal 12 23 = 10494625 := by decide +kernel
private theorem block24 : subtotal 12 24 = 10483174 := by decide +kernel
private theorem block25 : subtotal 12 25 = 10472843 := by decide +kernel
private theorem block26 : subtotal 12 26 = 10462959 := by decide +kernel
private theorem block27 : subtotal 12 27 = 10453970 := by decide +kernel
private theorem block28 : subtotal 12 28 = 10445706 := by decide +kernel
private theorem block29 : subtotal 12 29 = 10438062 := by decide +kernel
private theorem block30 : subtotal 12 30 = 5399640 := by decide +kernel
private theorem block31 : subtotal 12 31 = 0 := by decide +kernel

private theorem combine {n m x y : ℕ} (l : subtotal n (2*m) = x)
    (r : subtotal n (2*m+1) = y) : subtotal (n+1) m = x+y := by
  rw [subtotal, l, r]

attribute [local irreducible] subtotal

private theorem level13_0 : subtotal 13 0 = 63215295 :=
  @combine 12 0 45045016 18170279 block0 block1
private theorem level13_1 : subtotal 13 1 = 26016442 :=
  @combine 12 1 13609900 12406542 block2 block3
private theorem level13_2 : subtotal 13 2 = 23341690 :=
  @combine 12 2 11837388 11504302 block4 block5
private theorem level13_3 : subtotal 13 3 = 22415666 :=
  @combine 12 3 11285333 11130333 block6 block7
private theorem level13_4 : subtotal 13 4 = 21940203 :=
  @combine 12 4 11014832 10925371 block8 block9
private theorem level13_5 : subtotal 13 5 = 21650041 :=
  @combine 12 5 10854106 10795935 block10 block11
private theorem level13_6 : subtotal 13 6 = 21454259 :=
  @combine 12 6 10747533 10706726 block12 block13
private theorem level13_7 : subtotal 13 7 = 21313208 :=
  @combine 12 7 10671747 10641461 block14 block15
private theorem level13_8 : subtotal 13 8 = 21206745 :=
  @combine 12 8 10615054 10591691 block16 block17
private theorem level13_9 : subtotal 13 9 = 21123528 :=
  @combine 12 9 10571100 10552428 block18 block19
private theorem level13_10 : subtotal 13 10 = 21056676 :=
  @combine 12 10 10535909 10520767 block20 block21
private theorem level13_11 : subtotal 13 11 = 21001828 :=
  @combine 12 11 10507203 10494625 block22 block23
private theorem level13_12 : subtotal 13 12 = 20956017 :=
  @combine 12 12 10483174 10472843 block24 block25
private theorem level13_13 : subtotal 13 13 = 20916929 :=
  @combine 12 13 10462959 10453970 block26 block27
private theorem level13_14 : subtotal 13 14 = 20883768 :=
  @combine 12 14 10445706 10438062 block28 block29
private theorem level13_15 : subtotal 13 15 = 5399640 :=
  @combine 12 15 5399640 0 block30 block31

private theorem level14_0 : subtotal 14 0 = 89231737 :=
  @combine 13 0 63215295 26016442 level13_0 level13_1
private theorem level14_1 : subtotal 14 1 = 45757356 :=
  @combine 13 1 23341690 22415666 level13_2 level13_3
private theorem level14_2 : subtotal 14 2 = 43590244 :=
  @combine 13 2 21940203 21650041 level13_4 level13_5
private theorem level14_3 : subtotal 14 3 = 42767467 :=
  @combine 13 3 21454259 21313208 level13_6 level13_7
private theorem level14_4 : subtotal 14 4 = 42330273 :=
  @combine 13 4 21206745 21123528 level13_8 level13_9
private theorem level14_5 : subtotal 14 5 = 42058504 :=
  @combine 13 5 21056676 21001828 level13_10 level13_11
private theorem level14_6 : subtotal 14 6 = 41872946 :=
  @combine 13 6 20956017 20916929 level13_12 level13_13
private theorem level14_7 : subtotal 14 7 = 26283408 :=
  @combine 13 7 20883768 5399640 level13_14 level13_15

private theorem level15_0 : subtotal 15 0 = 134989093 :=
  @combine 14 0 89231737 45757356 level14_0 level14_1
private theorem level15_1 : subtotal 15 1 = 86357711 :=
  @combine 14 1 43590244 42767467 level14_2 level14_3
private theorem level15_2 : subtotal 15 2 = 84388777 :=
  @combine 14 2 42330273 42058504 level14_4 level14_5
private theorem level15_3 : subtotal 15 3 = 68156354 :=
  @combine 14 3 41872946 26283408 level14_6 level14_7

private theorem level16_0 : subtotal 16 0 = 221346804 :=
  @combine 15 0 134989093 86357711 level15_0 level15_1
private theorem level16_1 : subtotal 16 1 = 152545131 :=
  @combine 15 1 84388777 68156354 level15_2 level15_3

theorem total_checked : subtotal 17 0 = 373891935 :=
  @combine 16 0 221346804 152545131 level16_0 level16_1

end Prophet58.Margin
