import StairHull
import StairQuota

/-! Closed form for the joint sampled tables at every vertical
count of the family. The first inequality charges d+1 for each
extra tile. The second rounds a partial level up to a whole one. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs

variable {d g q e r k m n C : ℕ}

private theorem round_le (hg : 0<g) (hn : 0<n) :
    rounded (m*g) (n*g) k≤C ↔ k*m≤n*C := by
  rw [rounded_le (Nat.mul_pos hn hg),← mul_assoc,mul_right_comm n g C]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h hg,Nat.mul_le_mul_right _⟩

theorem Quota.cap (p : Quota d g q e r) : vertical d q e+r≤d*g*d := by
  rcases lt_or_eq_of_le p.size with lt|eq
  · have bound := Nat.mul_le_mul_right d (Nat.mul_le_mul_left d (show q+1≤g from lt))
    have small := Nat.mul_le_mul_left d p.stepSize
    rw [Nat.mul_succ] at small
    unfold vertical peak
    linarith only [bound,small,p.remainder]
  · obtain ⟨a,b⟩ := p.last eq
    rw [vertical,peak,a,b,eq,add_zero,add_zero,mul_comm d (d*g)]

theorem Quota.round (p : Quota d g q e r) :
    rounded ((d-1)*g) (d*g) (vertical d q e+r)=(d-1)*peak d q e+r := by
  have t := congrArg (fun z => z*r) p.toScale.step
  apply le_antisymm
  · rw [round_le p.positive p.toScale.hd,vertical]
    linarith only [t,Nat.zero_le r]
  · apply le_of_not_gt
    intro bad
    have f := (round_le (m:=d-1) (k:=vertical d q e+r) p.positive p.toScale.hd).mp le_rfl
    have m := Nat.mul_le_mul_left d bad
    rw [Nat.mul_succ] at m
    unfold vertical at f m
    linarith only [t,p.remainder,f,m]

theorem Quota.baseline (p : Quota d g q e r) :
    d*horizontal d g q e+(d+1)*(d-1)*peak d q e+e=(d-1)*g*height d := by
  apply Nat.eq_of_mul_eq_mul_left p.toScale.hd
  have x := p.area
  unfold columns vertical at x
  linarith only [x]

private theorem whole (p : Quota d g q e r) (Y : ℕ) :
    (d+1)*(vertical d q e+r)+d*Y≤d*g*height d ↔
    vertical d q e+r+peak d q e+bit r+Y≤g*height d := by
  unfold vertical bit
  have small := p.remainder
  split
  · rename_i z
    rw [z]
    constructor
    · intro h
      apply Nat.le_of_mul_le_mul_left _ p.toScale.hd
      linarith only [h]
    · intro h
      linarith only [Nat.mul_le_mul_left d h]
  · rename_i nz
    constructor
    · intro h
      apply le_of_not_gt
      intro bad
      have b := Nat.mul_le_mul_left d bad
      rw [Nat.mul_succ] at b
      linarith only [h,b,Nat.pos_of_ne_zero nz]
    · intro h
      linarith only [Nat.mul_le_mul_left d h,small]

private theorem second (p : Quota d g q e r) :
    (d+1)*(vertical d q e+r)+d*rounded (d*g) ((d-1)*g) k≤d*g*height d ↔
    d*k+(d-1)*(r+bit r)≤d*horizontal d g q e+e := by
  have hd : 0<d-1 := by have := p.large; omega
  rw [whole p]
  let s := vertical d q e+r+peak d q e+bit r
  let Y := rounded (d*g) ((d-1)*g) k
  have bound : k*d≤(d-1)*Y := (round_le p.positive hd).mp le_rfl
  have base := p.baseline
  have se : s=d*peak d q e+r+peak d q e+bit r := rfl
  constructor
  · intro h
    change s+Y≤g*height d at h
    linarith only [base,bound,Nat.mul_le_mul_left (d-1) h,
      congrArg (fun z => (d-1)*z) se]
  · intro h
    have low : k*d+(d-1)*s≤(d-1)*(g*height d) := by
      linarith only [base,h,congrArg (fun z => (d-1)*z) se]
    have fit : s≤g*height d := Nat.le_of_mul_le_mul_left
      ((Nat.le_add_left _ _).trans low) hd
    have left : Y≤g*height d-s := by
      apply (round_le p.positive hd).mpr
      rw [Nat.mul_sub]
      omega
    exact (Nat.add_le_add_left left s).trans_eq (Nat.add_sub_of_le fit)

theorem Quota.sampled (p : Quota d g q e r) :
    Sampled d g k (vertical d q e+r) ↔
      d*k+(d+1)*r≤d*horizontal d g q e+e ∧
      d*k+(d-1)*(r+bit r)≤d*horizontal d g q e+e := by
  have cap : rounded ((d-1)*g) (d*g) (vertical d q e+r)≤(d-1)*g*d := by
    rw [round_le p.positive p.toScale.hd]
    linarith only [Nat.mul_le_mul_right (d-1) p.cap]
  rw [p.toScale.tests,and_iff_right cap,and_iff_right p.cap,p.round,second p]
  exact and_congr_left fun _ => by
    constructor <;> intro h <;> linarith only [h,p.baseline]

theorem Quota.no_loss (p : Quota d g q e r) (eq : k+r=horizontal d g q e) :
    Sampled d g k (vertical d q e+r) ↔ r≤e ∧ (r=0 ∨ d-1≤e+r) := by
  rw [p.sampled,← eq,mul_add d k r,add_mul d 1 r,one_mul,mul_add (d-1),bit]
  have t := congrArg (fun z => z*r) p.toScale.step
  dsimp only at t
  rw [add_mul,one_mul] at t
  split
  · rename_i z
    rw [z]
    simp
  · rw [mul_one]
    omega

theorem Quota.charge (p : Quota d g q e r) :
    Sampled d g k (vertical d q e+r) ↔
      k+r+(if r≤e ∧ (r=0 ∨ d-1≤e+r) then 0 else 1)≤horizontal d g q e := by
  rcases lt_trichotomy (k+r) (horizontal d g q e) with low|eq|high
  · have pay := Nat.mul_le_mul_left d low
    rw [Nat.mul_succ] at pay
    have unit : (d-1)*bit r≤d := by unfold bit; split <;> simp
    have shift := congrArg (fun z => z*r) p.toScale.step
    have test : Sampled d g k (vertical d q e+r) := by
      rw [p.sampled]
      constructor
      · linarith only [pay,p.remainder,Nat.zero_le e]
      · linarith only [pay,unit,shift,Nat.zero_le r,Nat.zero_le e]
    exact iff_of_true test (by split <;> omega)
  · rw [p.no_loss eq]
    split <;> omega
  · have no : ¬Sampled d g k (vertical d q e+r) := by
      intro test
      have debit := Nat.mul_le_mul_left d high
      rw [Nat.mul_succ] at debit
      linarith only [debit,((p.sampled.mp test).1),p.stepSize,Nat.zero_le r]
    exact iff_of_false no (by split <;> omega)

#print axioms Quota.cap
#print axioms Quota.round
#print axioms Quota.sampled
#print axioms Quota.no_loss
#print axioms Quota.charge
end PalletLoading.Support.Sampling.Profile.Stairs
