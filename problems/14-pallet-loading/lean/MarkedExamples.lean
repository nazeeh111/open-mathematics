import MarkedFinish

/-! Examples from the marked-line argument and theorem dependencies. -/
namespace PalletLoading.Marked.Examples

/-- Column 5 of the 17 by 11 example. -/
theorem column_five :
    pack 3 [1,1,1,0] = ([0],[(0,1)]) ∧ restore 3 [0] [(0,1)] = some [1,1,1,0] := by
  decide

/-- Row 1 to row 2. The vacancy at 8 uses different ranks in the
two projections. One inserts a new phase and the other cancels a run. -/
theorem row_two :
    (2:ℤ)*2 ≡ 1 [ZMOD 3] ∧ (3:ℤ)*1 ≡ 1 [ZMOD 2] ∧
    vacancyRanks 2 3 6 [.tile 0,.other] 6 [.tile 0,.empty,.tile 2] = [1] ∧
    vacancyRanks 3 2 6 [.other,.tile 0] 6 [.other,.empty,.other] = [0] ∧
    advance 3 2 2 [0] 0 0 [] [1] = [0,2] ∧
    advance 2 0 1 [0] 0 0 [] [0] = [] := by
  decide

theorem row_five : advance 3 2 2 [0,2] 0 (-2) [] [] = [0] := by
  decide

/-- A vacancy can break a deleted block. Retaining only a reduced word
on a dirty transition can lose information even when the rank fits. -/
theorem deleted_run :
    normal 3 [0,0,0,2] = [2] ∧
    advance 3 1 2 [0,0,0,2] 0 0 [] [1] ≠ advance 3 1 2 [2] 0 0 [] [1] := by
  decide

/-- A 5 by 5 packing, scanning through the central marked column.
The pair of input streams records two ranks. There is no restoration
history because the column height is below a period. -/
def pinwheel : List Row :=
  [⟨0,[.A 0,.B 0],false⟩, ⟨0,[.A 0,.B 0],false⟩,
   ⟨0,[.A 0,.hole,.A 2],true⟩]

def one := encode 2 3 bottom (pinwheel.map Row.primary)

def two := encode 3 2 bottom (pinwheel.map Row.secondary)

def requests := pinwheel.map (header 2 3)

theorem pinwheel_data :
    readRows 2 3 requests one two = some [[.A 0,.hole,.A 2]] ∧
    one.map Record.after = [[],[],[1]] ∧ two.map Record.after = [[],[],[0]] ∧
    integerFields 0 one + integerFields 0 two = 2 ∧ bits requests = 2 := by
  have ok : Uniform 2 3 [(0,0),(2,3)] [(3,0),(0,2)] pinwheel := by
    simp only [Uniform,pinwheel,List.map_cons,List.map_nil,Consistent,Fits]
    decide
  exact ⟨readRows_correct (by decide) (by decide) (by decide) ok,by decide⟩

theorem malformed :
    restore 3 [1,2] [(3,0)] = none ∧ restore 3 [1,2] [(2,3)] = none ∧
    recoverMix 2 3 0 [2] [false] [0,2] [] = none := by
  decide

#print axioms normal_eq
#print axioms recovery
#print axioms restore_sound
#print axioms bounded
#print axioms no_restoration
#print axioms edits_total
#print axioms split_insert
#print axioms ranks_split
#print axioms length_change
#print axioms transition_of_coprime
#print axioms shared_cut
#print axioms origins_on_line
#print axioms sweep
#print axioms interleave
#print axioms readRows_correct
#print axioms restoration_count
#print axioms pair_budget
#print axioms orientation_count
#print axioms pair_fields
#print axioms read_windows
#print axioms blank_count
#print axioms column_origins
#print axioms from_real
#print axioms vacant_column
#print axioms vacant_window
#print axioms history_limits
#print axioms output_sound
#print axioms finish_sound
#print axioms original_sound
#print axioms column_five
#print axioms row_two
#print axioms row_five
#print axioms deleted_run
#print axioms pinwheel_data
#print axioms malformed
end PalletLoading.Marked.Examples
