import StairCore
import StairAppend

/-! Both attainable bounds for each vertical count. The cheaper
choice always applies, including the last complete block. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Fifteen Progression

variable {d g q e r k : ℕ}

theorem partial_block (p : Quota d g q e r) (room : q<g)
    (bill : k+r+(d-1-e)≤horizontal d g q e) :
    Guillotine (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r) := by
  let z := g-(q+1)
  have t : z+(q+1)=g := Nat.sub_add_cancel room
  obtain ⟨n,b,eq⟩ := p.toScale.residual p.stepSize p.remainder
  have w : q*(d*short d g)+d*short d g+z*(d*short d g)=width d g := by
    unfold width
    linarith only [congrArg (fun x => x*d*short d g) t]
  have h : q*(d-1)+n+z*((d-1)*(d+2))+r+(d-1-e)=horizontal d g q e := by
    have r₁ := Nat.sub_add_cancel (show e≤d-1 by have := p.stepSize; omega)
    have r₂ := Nat.sub_add_cancel (show e≤d+1 by have := p.stepSize; omega)
    have r₃ : d^2-1+1=d^2 := Nat.sub_add_cancel (Nat.pow_pos p.toScale.hd)
    linarith only [eq,p.count,r₁,congrArg (fun x => (d-1)*x) r₂,
      congrArg (fun x => x*(d-1)*(d+2)) t,congrArg (fun x => x*q) r₃,congrArg (fun x => x*e) p.toScale.step,
      congrArg (fun x => x*q*(d+1)) p.toScale.step]
  have v : q*(d*d)+(d*e+r)+z*0=vertical d q e+r := by unfold vertical peak; ring
  have plan := ((p.toScale.complete.across q).beside b).beside (p.toScale.pure_block.across z)
  rw [w,v] at plan
  exact guillotine_iff.mpr (plan.keep (by omega) le_rfl)

private theorem final_columns (p : Quota d g q e r) (small : e+2≤d)
    (bill : k+r+(e-q+bit r)≤horizontal d g q e) :
    RealSplit (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r) := by
  let j := min e q
  let C := fixedCols d g q j
  have split : j+(e-q)=e := by unfold j; omega
  have je : j≤e := min_le_left _ _
  have qg := p.size
  have strict (pos : 0<j) : q<g := by
    apply lt_of_le_of_ne qg
    intro eq
    have := (p.last eq).1
    omega
  have reserve : e+bit r≤(d-1)*(g-q) := by
    rcases lt_or_eq_of_le qg with lt|eq
    · have := Nat.le_mul_of_pos_right (d-1) (Nat.sub_pos_of_lt lt)
      unfold bit
      split <;> omega
    · obtain ⟨a,b⟩ := p.last eq
      simp [a,b,bit]
  have sum : C+j=(d-1)*(g-q) := Nat.sub_add_cancel (by omega)
  have tail : fixedCols d g q e+(e-q)=C := by unfold fixedCols; omega
  have area : d*q*short d g+j*long d g+C*long d g≤width d g := by
    unfold width
    linarith only [congrArg (fun x => x*long d g) sum,
      congrArg (fun x => x*(g-q)) p.toScale.ratio,
      congrArg (fun x => d*x*short d g) (Nat.sub_add_cancel qg),Nat.zero_le (g-q)]
  have head := Blueprint.core (e:=j) p.toScale (by omega) (min_le_right _ _) strict
  obtain ⟨n,slot,cost⟩ := p.toScale.suffix p.remainder (by omega : e-q+bit r≤C)
  have v : vertical d q j+((e-q)*d+r)=vertical d q e+r := by
    unfold vertical peak
    linarith only [congrArg (fun x => d*x) split]
  have h : k≤(d-1)*q+2*j+n := by
    unfold horizontal at bill
    linarith only [bill,cost,split,congrArg (fun x => x*(d+2)) tail]
  have plan := enlarge (join head slot.sound) area
  rw [v] at plan
  exact reduce plan h

theorem Quota.sufficient (p : Quota d g q e r) (h : feasible d g q e r k) :
    RealSplit (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r) := by
  unfold feasible fee at h
  rcases lt_or_eq_of_le p.size with lt|eq
  · by_cases full : d-1-e≤e-q+bit r
    · rw [min_eq_left full] at h
      exact (partial_block p lt h).sound
    · rw [min_eq_right (lt_of_not_ge full).le] at h
      exact final_columns p (by omega) h
  · obtain ⟨a,b⟩ := p.last eq
    have low := p.large
    apply final_columns p (by omega)
    simpa [a,b,bit] using h

#print axioms Quota.sufficient
end PalletLoading.Support.Sampling.Profile.Stairs
