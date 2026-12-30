import StairIndex
import StairAttain

/-! Exact guillotine frontier for every vertical count. The two
arguments of the minimum are witnessed by the two orientations
of the residual construction. In the upper bound they correspond
to an index above, or at most, the complete-block threshold. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Fifteen Tree

def cutFee (d e r : ℕ) := min (d-1-e) (e+bit r)

variable {d g q e r k : ℕ}

private theorem reference (p : Quota d g q e r) :
    horizontal d g q e+vertical d q e=(d+2)*(d-1)*g+q := by
  have step : d^2-1+1=d^2 := Nat.sub_add_cancel (Nat.pow_pos p.toScale.hd)
  unfold vertical peak
  linarith only [p.count,congrArg (fun x => x*q) step]

private theorem index_upper (p : Quota d g q e r)
    (h : Guillotine (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r)) :
    k+r+cutFee d e r≤horizontal d g q e := by
  have high := p.large
  have hd := p.toScale.hd
  have m : d∣height d := dvd_mul_right _ _
  have non : ¬d+1∣height d := by
    intro bad
    have k : d+1∣1 := by
      have full : d+1∣height d+1 := by
        rw [show height d+1=(d+1)*(d+1) by unfold height; ring]
        exact dvd_mul_right _ _
      exact (Nat.dvd_add_right bad).mp full
    have := Nat.le_of_dvd (by decide : 0<(1:ℕ)) k
    omega
  obtain ⟨C,idx⟩ := index (by omega : 2≤d) (p.toScale.cuts.mp h) m
  let P := (d-1)*g
  have z := reference p
  have eq : horizontal d g q e+vertical d q e=(d+2)*P+q := by
    unfold P
    rw [z,mul_assoc]
  have v : vertical d q e=d*(d*q+e) := rfl
  have cols : columns d g=d*P := rfl
  rcases le_or_gt C (P+q) with low|large
  · have bound := idx.odd non
    have less := Nat.mul_le_mul_left (d*(d+1)) low
    rw [verticalSum,cols,height] at bound
    have small : d*(k+r+e)+r≤d*horizontal d g q e := by
      linarith only [bound,less,congrArg (fun t => d*t) eq,v]
    have use : k+r+(e+bit r)≤horizontal d g q e := by
      unfold bit
      split
      · rw [add_zero]
        exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans small) hd
      · rename_i ne
        apply le_of_not_gt
        intro bad
        have amount := Nat.mul_le_mul_left d bad
        rw [Nat.mul_succ] at amount
        linarith only [amount,small,Nat.pos_of_ne_zero ne]
    exact (Nat.add_le_add_left (min_le_right _ _) _).trans use
  · have bound := idx.side
    have dh : height d/d=d+2 := Nat.mul_div_cancel_left _ hd
    rw [horizontalSum,dh,cols] at bound
    have bigger := Nat.mul_le_mul_left (d*(d-1)) large
    rw [Nat.mul_succ] at bigger
    have almost : d*(k+r+(d-1))≤d*(horizontal d g q e+e)+r := by
      have step := p.toScale.step
      linarith only [bigger,bound,congrArg (fun t => d*t) eq,v,
        congrArg (fun t => t*(vertical d q e+r)) step,
        congrArg (fun t => d*P*t) step,congrArg (fun t => d*q*t) step]
    have integer : k+r+(d-1)≤horizontal d g q e+e := by
      apply le_of_not_gt
      intro bad
      have cost := Nat.mul_le_mul_left d bad
      rw [Nat.mul_succ] at cost
      have := p.remainder
      omega
    unfold cutFee
    have := p.stepSize
    omega

private theorem index_lower (p : Quota d g q e r)
    (cost : k+r+(e+bit r)≤horizontal d g q e) (space : e+bit r≤(d-1)*(g-q)) :
    Guillotine (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r) := by
  obtain ⟨n,grid,eq⟩ := p.toScale.suffix p.remainder space
  have w : q*(d*short d g)+((d-1)*(g-q))*long d g≤width d g := by
    unfold width
    linarith only [congrArg (fun t => t*(g-q)) p.toScale.ratio,
      congrArg (fun t => t*d*short d g) (Nat.sub_add_cancel p.size),Nat.zero_le (g-q)]
  have v : q*(d*d)+(e*d+r)=vertical d q e+r := by unfold vertical peak; ring
  have counts : fixedCols d g q e+e=(d-1)*(g-q) :=
    Nat.sub_add_cancel ((Nat.le_add_right _ _).trans space)
  have h : k≤q*(d-1)+n := by
    unfold horizontal at cost
    linarith only [eq,cost,congrArg (fun t => t*(d+2)) counts]
  have plan := ((p.toScale.complete.across q).beside grid).pad w le_rfl
  rw [v] at plan
  exact guillotine_iff.mpr (plan.keep h le_rfl)

theorem Quota.guillotine (p : Quota d g q e r) :
    Guillotine (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r) ↔
    k+r+cutFee d e r≤horizontal d g q e := by
  refine ⟨index_upper p,?_⟩
  intro cost
  unfold cutFee at cost
  rcases lt_or_eq_of_le p.size with lt|eq
  · rcases le_total (d-1-e) (e+bit r) with h|h
    · rw [min_eq_left h] at cost
      exact partial_block p lt cost
    · rw [min_eq_right h] at cost
      have := Nat.le_mul_of_pos_right (d-1) (Nat.sub_pos_of_lt lt)
      exact index_lower p cost (by omega)
  · obtain ⟨z,t⟩ := p.last eq
    subst e
    subst r
    simp [bit] at cost
    exact index_lower p (by simpa [bit] using cost) (by simp [bit])

#print axioms Quota.guillotine
end PalletLoading.Support.Sampling.Profile.Stairs
