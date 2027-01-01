import StrandReplay
import StrandNetwork
open PalletLoading.Strands

-- A vacancy, a first eligible edge at x=6, and a pair already forced at the right.
#eval replay #[1, 3, 7, 6, 1, 3, 0, 1, 0, 3, 0, 1, -1, 0, 0]
#eval replay #[0, 3, 7, 6, 1, 3, 0, 0, 1, 3, 1, 0, -1, 0, 0]
#eval replay #[1, 0, 0, 1, 1, 1, 0, 1, 0]
#eval replay #[2, 1, 4, 17, 1, 0]
#eval replay #[2, 3, 5, 4, 2, 2]

#print axioms crt_iff
#print axioms fromLeft_cut
#print axioms forward_formula
#print axioms backward_formula
#print axioms sweep_iff
#print axioms two_iff
#print axioms before_valid
#print axioms before_changes
#print axioms before_unique
#print axioms before_eligible
#print axioms feasible_iff
#print axioms Cert.endpoint_keys
#print axioms Trace.cert
#print axioms Trace.feasible
#print axioms readBit_iff
#print axioms localArc_iff
#print axioms trace_port
#print axioms complete_endpoint
#print axioms network_iff
#print axioms complete_unique
