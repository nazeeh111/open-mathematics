import TransferEast
import TransferWest
import PhysicalSites

namespace ThreeRows.Transmission

theorem all_moves : AllMoves := by
  intro d e
  cases d <;> cases e
  · exact ⟨no_eastXX,no_westXX⟩
  · exact ⟨no_eastXY,no_westXY⟩
  · exact ⟨no_eastXZ,no_westXZ⟩
  · exact ⟨no_eastYX,no_westYX⟩
  · exact ⟨no_eastYY,no_westYY⟩
  · exact ⟨no_eastYZ,no_westYZ⟩
  · exact ⟨no_eastZX,no_westZX⟩
  · exact ⟨no_eastZY,no_westZY⟩
  · exact ⟨no_eastZZ,no_westZZ⟩

/-- The ranks in the finite window restrictions and the two sets of end
paths suffice to recover a valid strip order, for any number of passes
and tests. Atlas imposes the raw hinges but no registration hypotheses. -/
theorem project_order {f : Program} {a : Readings} (h : Atlas f a) (B : Boundary f a) :
    FeasibleReading f (read a) :=
  project h B all_moves

/-- A purely syntactic sufficient condition on a labelled physical map
for the projection implication. Locations and boundary sites refer to
the edges and pages only, before any rank is assigned. -/
theorem project_valid_stack {n : Nat} (hn : 0 < n) (m : MapFolding.Assignment n)
    {f : Program} {a : Readings} (locates : Located (Physical.problem m) f a)
    (boundary : BoundarySites (Physical.problem m) f a)
    (flat : ∃ o, MapFolding.ValidStack m o) : ∃ p, FeasibleReading f p := by
  obtain ⟨r,h,b⟩ := observed_of_stack hn m locates boundary flat
  exact ⟨read (readCells r a),project_order h b⟩

end ThreeRows.Transmission
