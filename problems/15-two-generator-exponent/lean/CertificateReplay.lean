import CertificateData

namespace BitColumns.Example

set_option maxHeartbeats 50000000

private theorem part65 : verifyAt witness 65 = true := by decide +kernel
private theorem part20 : verifyAt witness 20 = true := by decide +kernel
private theorem part44 : verifyAt witness 44 = true := by decide +kernel
private theorem part77 : verifyAt witness 77 = true := by decide +kernel

theorem replay : verifies witness = true := by
  simp only [verifies, testParts, List.all_cons, List.all_nil,
    part65, part20, part44, part77]
  rfl

/-- Removing the potential entries must fail the gradient test for the
identity linear part. The coefficient entries are left unchanged. -/
theorem detects_missing_potentials :
    verify { witness with atVertex := fun _ _ => (0, []) } 65 65 = false := by
  decide +kernel

#print axioms detects_missing_potentials
#print axioms replay
end BitColumns.Example
