import MaskFilter

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace FormulaAvoidability.B5.Marked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem part_64_0 : Checked (smallInitial 64 0 10 299) 0 1 := by
  rw [← Filter.masked_eq]
  decide +kernel
private theorem part_64_1 : Checked (smallInitial 64 0 10 299) 1 1 := by
  rw [← Filter.masked_eq]
  decide +kernel
private theorem part_64_2 : Checked (smallInitial 64 0 10 299) 2 1 := by
  rw [← Filter.masked_eq]
  decide +kernel
private theorem part_64_3 : Checked (smallInitial 64 0 10 299) 3 1 := by
  rw [← Filter.masked_eq]
  decide +kernel
private theorem part_64_4 : Checked (smallInitial 64 0 10 299) 4 1 := by
  rw [← Filter.masked_eq]
  decide +kernel
private theorem part_64_5 : Checked (smallInitial 64 0 10 299) 5 1 := by
  rw [← Filter.masked_eq]
  decide +kernel
private theorem part_64_6 : Checked (smallInitial 64 0 10 299) 6 1 := by
  rw [← Filter.masked_eq]
  decide +kernel
private theorem part_64_7 : Checked (smallInitial 64 0 10 299) 7 1 := by
  rw [← Filter.masked_eq]
  decide +kernel
private theorem part_64_8 : Checked (smallInitial 64 0 10 299) 8 1 := by
  rw [← Filter.masked_eq]
  decide +kernel
private theorem part_64_9 : Checked (smallInitial 64 0 10 299) 9 1 := by
  rw [← Filter.masked_eq]
  decide +kernel

theorem Binary0064 : Checked flatInitial 64 1 :=
  mergeInitial (x:=64) (depth:=0) (count:=10) (salt:=299) (by decide)
    (Checked.join (Checked.join (Checked.join part_64_0
    part_64_1)
    (Checked.join part_64_2
    (Checked.join part_64_3
    part_64_4)))
    (Checked.join (Checked.join part_64_5
    part_64_6)
    (Checked.join part_64_7
    (Checked.join part_64_8
    part_64_9))))

#print axioms Binary0064

end FormulaAvoidability.B5.Marked
