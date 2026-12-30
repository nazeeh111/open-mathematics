import StairTrace

/-! Parameters and changes of length in the staircase family.
The horizontal and vertical profiles are transported independently.
The two exact inequalities allow either direction of transport. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open AxisChange

def short (d g : ℕ) := (d-1)*g+1
def long (d g : ℕ) := d*g+1
def width (d g : ℕ) := d*g*short d g
def board (d g : ℕ) := d*long d g+short d g
def columns (d g : ℕ) := d*((d-1)*g)

structure Scale (d g : ℕ) : Prop where
  large : 3≤d
  positive : 0<g

variable {d g i j : ℕ}

theorem Scale.hd (a : Scale d g) : 0<d := by have := a.large; omega
theorem Scale.ha (d g : ℕ) : 0<short d g := Nat.succ_pos _
theorem Scale.hb (d g : ℕ) : 0<long d g := Nat.succ_pos _

theorem Scale.step (a : Scale d g) : d-1+1=d := Nat.sub_add_cancel a.hd

theorem Scale.shift (a : Scale d g) : short d g+g=long d g := by
  unfold short long
  have e := congrArg (fun z => z*g) a.step
  linarith

theorem Scale.ratio (a : Scale d g) : d*short d g=(d-1)*long d g+1 := by
  unfold short long
  linarith only [a.step]

theorem Scale.small (a : Scale d g) : short d g≤d*g ∧ d*g<2*short d g := by
  have first := a.shift
  have second : g≤(d-1)*g := Nat.le_mul_of_pos_left _ (by have := a.large; omega)
  have h := a.positive
  unfold short long at first
  unfold short
  omega

theorem Scale.left (a : Scale d g) :
    FitsInto (width d g) (long d g) (short d g) (columns d g) d (d-1) := by
  intro i j fit
  have low : i<short d g := by
    apply lt_of_not_ge
    intro bad
    have e : short d g*long d g=width d g+short d g := by unfold width long; ring
    have u := Nat.mul_le_mul_right (long d g) bad
    have := Scale.ha d g
    omega
  apply le_of_not_gt
  intro bad
  have u := Nat.mul_le_mul_left (short d g) bad
  rw [Nat.mul_succ] at u
  unfold columns at u
  unfold width at fit
  linarith only [low,u,Nat.mul_le_mul_left (d-1) fit,congrArg (fun t => i*t) a.ratio]

theorem Scale.left_back (a : Scale d g) :
    FitsInto (columns d g) d (d-1) (width d g) (long d g) (short d g) := by
  intro i j fit
  apply Nat.le_of_mul_le_mul_left _ (show 0<d-1 by have := a.large; omega)
  unfold width
  unfold columns at fit
  linarith only [Nat.mul_le_mul_left (short d g) fit,congrArg (fun t => i*t) a.ratio,Nat.zero_le i]

theorem Scale.right (a : Scale d g) :
    FitsInto (board d g) (long d g) (short d g) (height d) (d+1) d := by
  intro i j fit
  unfold board at fit
  have low : i≤d := by
    apply le_of_not_gt
    intro bad
    have u := Nat.mul_le_mul_right (long d g) bad
    rw [Nat.succ_mul] at u
    have := a.shift
    have p := a.positive
    omega
  unfold height
  by_cases zero : i=0
  · subst i
    have total : j≤d+2 := by
      apply le_of_not_gt
      intro bad
      have u := Nat.mul_le_mul_right (short d g) bad
      rw [Nat.succ_mul] at u
      linarith only [fit,u,a.small.2,congrArg (fun t => d*t) a.shift]
    linarith only [Nat.mul_le_mul_right d total]
  have total : i+j≤d+1 := by
    apply le_of_not_gt
    intro bad
    have u := Nat.mul_le_mul_right (short d g) bad
    rw [Nat.succ_mul] at u
    have positive := Nat.le_mul_of_pos_left g (Nat.pos_of_ne_zero zero)
    have e : d*g+1=long d g := rfl
    linarith only [fit,u,positive,e,a.shift,congrArg (fun t => i*t) a.shift,
      congrArg (fun t => d*t) a.shift]
  linarith only [low,Nat.mul_le_mul_right d total]

theorem Scale.right_back (a : Scale d g) :
    FitsInto (height d) (d+1) d (board d g) (long d g) (short d g) := by
  intro i j fit
  unfold height at fit
  unfold board
  have low : i≤d := by
    apply le_of_not_gt
    intro bad
    have u := Nat.mul_le_mul_right (d+1) bad
    rw [Nat.succ_mul] at u
    linarith only [fit,u,Nat.zero_le (j*d)]
  by_cases zero : i=0
  · subst i
    have cap : j≤d+2 := by
      apply Nat.le_of_mul_le_mul_right _ a.hd
      linarith only [fit]
    linarith only [Nat.mul_le_mul_right (short d g) cap,
      a.small.1,congrArg (fun t => d*t) a.shift]
  have total : i+j≤d+1 := by
    apply le_of_not_gt
    intro bad
    have u := Nat.mul_le_mul_right d bad
    rw [Nat.succ_mul] at u
    linarith only [fit,u,Nat.pos_of_ne_zero zero]
  linarith only [Nat.mul_le_mul_right (short d g) total,Nat.mul_le_mul_right g low,
    congrArg (fun t => i*t) a.shift,congrArg (fun t => d*t) a.shift]

#print axioms Scale.left
#print axioms Scale.left_back
#print axioms Scale.right
#print axioms Scale.right_back
end PalletLoading.Support.Sampling.Profile.Stairs
