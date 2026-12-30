import StairSampled
import StairLoss
import StairGuillotine
import Mathlib.Tactic.SplitIfs

/-! All three horizontal frontiers for every prescribed vertical
count. The single term at the end of each bound is the loss from a
common unrounded count. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Fifteen Progression

def sampleFee (d e r : ℕ) :=
  if r≤e ∧ (r=0 ∨ d-1≤e+r) then 0 else 1

variable {d g q e r k l : ℕ}

theorem Quota.of_split (a : Scale d g) (he : e<d) (hr : r<d)
    (cap : vertical d q e+r≤d*g*d) : Quota d g q e r := by
  unfold vertical peak at cap
  have le : q≤g := by
    apply Nat.le_of_mul_le_mul_left _ a.hd
    apply Nat.le_of_mul_le_mul_left _ a.hd
    linarith only [cap,Nat.zero_le (d*e),Nat.zero_le r]
  refine ⟨a,le,he,hr,?_⟩
  intro z
  subst q
  have lower := Nat.le_mul_of_pos_left e a.hd
  constructor <;> linarith only [cap,Nat.zero_le r,Nat.zero_le e,lower]

theorem Quota.real (p : Quota d g q e r) :
    RealSplit (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r) ↔
    k+r+fee d q e r≤horizontal d g q e :=
  ⟨p.necessary,p.sufficient⟩

theorem Quota.comparison (p : Quota d g q e r) :
    sampleFee d e r≤fee d q e r ∧ fee d q e r≤cutFee d e r ∧
      r+cutFee d e r≤horizontal d g q e := by
  have small := p.stepSize
  have hd := p.large
  have hr := p.remainder
  have compare : sampleFee d e r≤fee d q e r ∧ fee d q e r≤cutFee d e r := by
    unfold sampleFee fee cutFee bit
    split_ifs <;> omega
  refine ⟨compare.1,compare.2,?_⟩
  rcases lt_or_eq_of_le p.size with h|h
  · have t := Nat.le_mul_of_pos_right (d-1) (Nat.sub_pos_of_lt h)
    have eq : fixedCols d g q e+e=(d-1)*(g-q) := Nat.sub_add_cancel (by omega)
    have bound := Nat.mul_le_mul_right (fixedCols d g q e) (show 2≤d+2 by omega)
    have := p.remainder
    unfold horizontal cutFee
    omega
  · obtain ⟨a,b⟩ := p.last h
    simp [a,b,cutFee,bit]

theorem Quota.frontiers (p : Quota d g q e r) (k : ℕ) :
    let W := width d g
    let H := board d g
    let a := short d g
    let b := long d g
    let l := vertical d q e+r
    let A := (d+2)*(d-1)*g-(d^2-1)*q-d*e-r
    (Sampled d g k l ↔ k≤A-sampleFee d e r) ∧
    (RealSplit W H a b k l ↔ k≤A-fee d q e r) ∧
    (Guillotine W H a b k l ↔ k≤A-cutFee d e r) := by
  dsimp only
  rw [p.charge,p.real,p.guillotine]
  have sample : (if r≤e ∧ (r=0 ∨ d-1≤e+r) then 0 else 1)=sampleFee d e r := rfl
  rw [sample]
  have x := p.count
  have y := p.comparison
  omega

theorem Scale.frontiers (a : Scale d g) (k l : ℕ) :
    let q := l/d/d
    let e := (l/d)%d
    let r := l%d
    let W := width d g
    let H := board d g
    let x := short d g
    let y := long d g
    let A := (d+2)*(d-1)*g-(d^2-1)*q-d*e-r
    (Sampled d g k l ↔ l≤d^2*g ∧ k≤A-sampleFee d e r) ∧
    (RealSplit W H x y k l ↔ l≤d^2*g ∧ k≤A-fee d q e r) ∧
    (Guillotine W H x y k l ↔ l≤d^2*g ∧ k≤A-cutFee d e r) := by
  let q := l/d/d
  let e := (l/d)%d
  let r := l%d
  have eq : vertical d q e+r=l := by
    unfold vertical peak q e r
    rw [Nat.div_add_mod,Nat.div_add_mod]
  have bound : d^2*g=d*g*d := by ring
  by_cases ok : l≤d^2*g
  · have p : Quota d g q e r := Quota.of_split a (Nat.mod_lt _ a.hd) (Nat.mod_lt _ a.hd)
      (by rw [eq,← bound]; exact ok)
    have t := p.frontiers k
    dsimp only at t ⊢
    rw [eq] at t
    simpa only [and_iff_right ok] using t
  · have no : ¬Sampled d g k l := fun h =>
      ok (((a.tests.mp h).2.1).trans_eq bound.symm)
    have physically : ¬RealSplit (width d g) (board d g) (short d g) (long d g) k l :=
      fun h => no (h.tables (Scale.ha _ _) (Scale.hb _ _))
    have cuts : ¬Guillotine (width d g) (board d g) (short d g) (long d g) k l :=
      fun h => physically h.sound
    simp [no,physically,cuts,ok]

#print axioms Quota.of_split
#print axioms Quota.real
#print axioms Quota.comparison
#print axioms Quota.frontiers
#print axioms Scale.frontiers
end PalletLoading.Support.Sampling.Profile.Stairs
