import StairAll

/-! Sharp worst-case discrepancies. A fixed vertical count can cost
as many as half of d−1 horizontal tiles under a slicing requirement.
The examples attain that exact loss one tile below the unrestricted
optimum. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs

variable {d g q e r : ℕ}

theorem fee_limits (hd : 3≤d) (he : e<d) (hr : r<d) :
    sampleFee d e r≤fee d q e r ∧
    fee d q e r≤cutFee d e r ∧
    cutFee d e r≤sampleFee d e r+(d-1)/2 ∧
    cutFee d e r≤fee d q e r+q := by
  unfold sampleFee fee cutFee bit
  split_ifs <;> omega

theorem half (hd : 3≤d) (q : ℕ) :
    let m := (d-1)/2
    sampleFee d m 0=0 ∧ fee d q m 0=m-q ∧ cutFee d m 0=m := by
  dsimp only
  unfold sampleFee fee cutFee bit
  split_ifs <;> omega

theorem Quota.gaps (a : Quota d g q e r) :
    let S := horizontal d g q e-r-sampleFee d e r
    let F := horizontal d g q e-r-fee d q e r
    let G := horizontal d g q e-r-cutFee d e r
    G≤F ∧ F≤S ∧ S-G≤(d-1)/2 ∧ F-G≤q := by
  have le := fee_limits (q:=q) (r:=r) a.large a.stepSize a.remainder
  omega

theorem Quota.sharp (a : Quota d g q ((d-1)/2) 0) :
    let m := (d-1)/2
    let k := horizontal d g q m
    (k-sampleFee d m 0)-(k-fee d q m 0)=m-q ∧
    (k-fee d q m 0)-(k-cutFee d m 0)=min m q := by
  have eq := half a.large q
  have bound := a.comparison.2.2
  dsimp only at eq ⊢
  omega

#print axioms fee_limits
#print axioms half
#print axioms Quota.gaps
#print axioms Quota.sharp
end PalletLoading.Support.Sampling.Profile.Stairs
