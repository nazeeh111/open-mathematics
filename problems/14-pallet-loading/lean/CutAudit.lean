import CutPrograms

/-! Check all public theorems from a separate importing module. -/
open PalletLoading PalletLoading.Cuts

#check Pattern.five_cut
#check Pattern.floor_at
#check Pattern.transpose
#check Pattern.integer_iff
#check ChainLeaf.make
#check ChainLeaf.closed
#check Closed.wheel
#check separation
#check top
#check example43
#check exponential
#check tree_subset
#check read_pair
#check program_bound
#check program_iff
#check tree_iff
#check example_reader

#print axioms PalletLoading.Cuts.ChainLeaf.sound
#print axioms PalletLoading.Cuts.ChainLeaf.transpose
#print axioms PalletLoading.Cuts.ChainLeaf.closed
#print axioms PalletLoading.Cuts.base
#print axioms PalletLoading.Cuts.Closed.next
#print axioms PalletLoading.Cuts.Closed.above
#print axioms PalletLoading.Cuts.Closed.wheel
#print axioms PalletLoading.Cuts.Side.pos
#print axioms PalletLoading.Cuts.Side.ne
#print axioms PalletLoading.Cuts.no_tile
#print axioms PalletLoading.Cuts.residue_b
#print axioms PalletLoading.Cuts.bar_cost
#print axioms PalletLoading.Cuts.thin_cost
#print axioms PalletLoading.Cuts.Closed.facts
#print axioms PalletLoading.Cuts.Pattern.nonneg
#print axioms PalletLoading.Cuts.Pattern.five_cut
#print axioms PalletLoading.Cuts.Pattern.reflected
#print axioms PalletLoading.Cuts.Pattern.transpose
#print axioms PalletLoading.Cuts.Pattern.floor_at
#print axioms PalletLoading.Cuts.Pattern.round
#print axioms PalletLoading.Cuts.Pattern.restrict
#print axioms PalletLoading.Cuts.program_bound
#print axioms PalletLoading.Cuts.program_iff
#print axioms PalletLoading.Cuts.tree_iff
#print axioms PalletLoading.Cuts.example_reader
#print axioms PalletLoading.Cuts.Pattern.cast
#print axioms PalletLoading.Cuts.Pattern.integer_iff
#print axioms PalletLoading.Cuts.Pattern.controlled
#print axioms PalletLoading.Cuts.Pattern.sound
#print axioms PalletLoading.Cuts.Pattern.grid
#print axioms PalletLoading.Cuts.Pattern.lower
#print axioms PalletLoading.Cuts.Pattern.upper
#print axioms PalletLoading.Cuts.Pattern.criterion
#print axioms PalletLoading.Cuts.separation
#print axioms PalletLoading.Cuts.top
#print axioms PalletLoading.Cuts.example43
#print axioms PalletLoading.Cuts.exponential
#print axioms PalletLoading.Cuts.first_subset
#print axioms PalletLoading.Cuts.tree_subset
#print axioms PalletLoading.Cuts.tree_upper
#print axioms PalletLoading.Cuts.residues
#print axioms PalletLoading.Cuts.local_bound
#print axioms PalletLoading.Cuts.board_score
#print axioms PalletLoading.Cuts.score_next
#print axioms PalletLoading.Cuts.score_above
#print axioms PalletLoading.Cuts.score_wheel
#print axioms PalletLoading.Cuts.vertical_false
#print axioms PalletLoading.Cuts.horizontal_false
#print axioms PalletLoading.Cuts.Wheel.impossible
#print axioms PalletLoading.Cuts.Side.gcd
#print axioms PalletLoading.Cuts.read_pair
#print axioms PalletLoading.Cuts.pair_accepts

example : FirstOrder 43 26 7 52 := (example43 52).1.mpr le_rfl
example : ¬ FirstOrder 43 26 7 53 := fun p => absurd ((example43 53).1.mp p) (by decide)
example : Enlarged 43 26 7 52 := (example43 52).2.1.mpr le_rfl
example : ¬ Enlarged 43 26 7 53 := fun p => absurd ((example43 53).2.1.mp p) (by decide)
example : RealPacks 43 26 3 7 53 := (example43 53).2.2.mpr le_rfl
example : ¬ RealPacks 43 26 3 7 54 := fun p => absurd ((example43 54).2.2.mp p) (by decide)

example : Enlarged 91 38 10 114 :=
  (top (b:=10) (d:=3) (J:=3) rfl (by decide) (by decide) 114).2.1.mpr le_rfl

example : ¬ Enlarged 91 38 10 115 := fun p =>
  absurd ((top (b:=10) (d:=3) (J:=3) rfl (by decide) (by decide) 115).2.1.mp p) (by decide)

example : RealPacks 91 38 3 10 115 :=
  (top (b:=10) (d:=3) (J:=3) rfl (by decide) (by decide) 115).2.2.mpr le_rfl

example : Enlarged 22 26 7 26 :=
  (separation (b:=7) (d:=2) (J:=1) (r:=5) rfl (by decide) (by decide)
    (by decide) (by decide) 26).2.1.mpr le_rfl

example : FirstOrder 43 23 7 46 :=
  (separation (b:=7) (d:=2) (J:=2) (r:=2) rfl (by decide) (by decide)
    (by decide) (by decide) 46).1.mpr le_rfl
