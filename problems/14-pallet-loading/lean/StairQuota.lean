import StairParameters

/-! General prescribed vertical count d²q+de+r, with 0≤e,r<d.
The final partial block fits whenever q<g. The additional loss
has two alternatives, one for each construction. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs

structure Quota (d g q e r : ℕ) : Prop extends Scale d g where
  size : q≤g
  stepSize : e<d
  remainder : r<d
  last : q=g → e=0 ∧ r=0

def bit (r : ℕ) := if r=0 then 0 else 1
def fee (d q e r : ℕ) := min (d-1-e) (e-q+bit r)
def feasible (d g q e r k : ℕ) := k+r+fee d q e r≤horizontal d g q e

variable {d g q e r k : ℕ}

theorem Quota.sum (p : Quota d g q e r) :
    fixedCols d g q e+e+(d-1)*q=(d-1)*g := by
  have room : e≤(d-1)*(g-q) := by
    rcases lt_or_eq_of_le p.size with small|eq
    · have t := Nat.le_mul_of_pos_right (d-1) (Nat.sub_pos_of_lt small)
      have := p.stepSize
      omega
    · exact (p.last eq).1.trans_le (Nat.zero_le _)
  rw [fixedCols,Nat.sub_add_cancel room,← mul_add,Nat.sub_add_cancel p.size]

theorem Quota.count (p : Quota d g q e r) :
    horizontal d g q e+(d^2-1)*q+d*e=(d+2)*(d-1)*g := by
  have h : d^2-1=(d-1)*(d+1) := by
    have eq : (d-1)*(d+1)+1=d^2 := by
      linarith only [congrArg (fun x => x*(d+1)) p.toScale.step]
    omega
  rw [h,horizontal]
  linarith only [congrArg (fun x => (d+2)*x) p.sum]

theorem Quota.weight (p : Quota d g q e r) :
    d*fixedCols d g q e+(d-1)*peak d q e+e=columns d g := by
  unfold columns peak
  linarith only [congrArg (fun x => d*x) p.sum,congrArg (fun x => x*e) p.toScale.step]

theorem Quota.balance (p : Quota d g q e r) :
    d*horizontal d g q e+(d-1)*vertical d q e=(d+1)*columns d g+d*fixedCols d g q e := by
  unfold horizontal vertical peak columns
  linarith only [congrArg (fun x => d*(d+1)*x) p.sum,
    congrArg (fun x => d*e*x) p.toScale.step]

theorem Quota.area (p : Quota d g q e r) :
    d*(horizontal d g q e*d)+(d-1)*(vertical d q e*(d+1))+d*e=height d*columns d g := by
  have eq := congrArg (fun x => d*x) p.balance
  unfold height
  unfold vertical at eq ⊢
  linarith only [eq,congrArg (fun x => d*x) p.weight]

theorem Quota.square (p : Quota d g q e r) :
    d*horizontal d g q e+(d+1)*vertical d q e+d*q=
      height d*((d-1)*g+q)+d*e := by
  have hd := p.toScale.hd
  have x : d^2-1+1=d^2 := Nat.sub_add_cancel (show 1≤d^2 by exact Nat.pow_pos hd)
  unfold height vertical peak
  linarith only [congrArg (fun z => d*z) p.count,
    congrArg (fun z => d*q*z) x]

theorem Quota.room (p : Quota d g q e r) : r+fee d q e r≤horizontal d g q e := by
  rcases lt_or_eq_of_le p.size with small|eq
  · have f : fixedCols d g q e+e=(d-1)*(g-q) := by
      have h := Nat.le_mul_of_pos_right (d-1) (Nat.sub_pos_of_lt small)
      have t := p.stepSize
      exact Nat.sub_add_cancel (by omega)
    have large := Nat.le_mul_of_pos_right (d-1) (Nat.sub_pos_of_lt small)
    have fee_le : fee d q e r≤d-1-e := min_le_left _ _
    have bound := Nat.mul_le_mul_right (fixedCols d g q e) (show 2≤d+2 by omega)
    have := p.remainder
    unfold horizontal
    omega
  · obtain ⟨a,b⟩ := p.last eq
    subst e
    subst r
    simp [fee,bit]

theorem Quota.formula (p : Quota d g q e r) :
    feasible d g q e r k ↔
    k≤(d+2)*(d-1)*g-(d^2-1)*q-d*e-r-fee d q e r := by
  have x := p.count
  have y := p.room
  unfold feasible
  omega

#print axioms Quota.sum
#print axioms Quota.area
#print axioms Quota.formula
end PalletLoading.Support.Sampling.Profile.Stairs
