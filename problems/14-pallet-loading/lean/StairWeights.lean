import StairTree

/-! Width and height sums in normalized slicing trees.
All tiles have width at least d−1 and height at least d.
When d+1 does not divide the height, the height sum improves
by the difference between d times the number of slots and the width. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
namespace Tree

def verticalSum (d k l : ℕ) := d*k+(d+1)*l
def horizontalSum (d k l : ℕ) := d*k+(d-1)*l

variable {d W H U V k l K L x y : ℕ}

theorem more {s : ℕ} (hs : 0<s) (x y : ℕ) : x/s+y/s≤(x+y)/s := by
  apply (Nat.le_div_iff_mul_le hs).mpr
  rw [add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem add_v (d k l K L : ℕ) :
    verticalSum d (k+K) (l+L)=verticalSum d k l+verticalSum d K L := by
  unfold verticalSum
  ring

theorem add_h (d k l K L : ℕ) :
    horizontalSum d (k+K) (l+L)=horizontalSum d k l+horizontalSum d K L := by
  unfold horizontalSum
  ring

theorem limits (hd : 2≤d) (p : Tree d d (d-1) (d+1) W H k l) :
    verticalSum d k l≤H*(W/(d-1)) ∧ horizontalSum d k l≤(H/d)*W := by
  have hp : 0<d-1 := by omega
  have pos : 0<d := by omega
  induction p with
  | empty W H => simp [verticalSum,horizontalSum]
  | hor =>
    have slot : 1≤d/(d-1) := (Nat.le_div_iff_mul_le hp).mpr (by simp)
    simp only [verticalSum,horizontalSum,mul_zero,mul_one,add_zero,Nat.div_self pos,one_mul]
    exact ⟨Nat.le_mul_of_pos_right _ slot,le_rfl⟩
  | ver =>
    have slot : 1≤(d+1)/d := (Nat.le_div_iff_mul_le pos).mpr (by simp)
    simp only [verticalSum,horizontalSum,mul_zero,mul_one,zero_add,Nat.div_self hp]
    exact ⟨le_rfl,Nat.le_mul_of_pos_left _ slot⟩
  | @beside W H U k l K L _ _ a b =>
    rw [add_v,add_h,mul_add (H/d)]
    refine ⟨(Nat.add_le_add a.1 b.1).trans ?_,Nat.add_le_add a.2 b.2⟩
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (more hp W U)
  | @above W H V k l K L _ _ a b =>
    rw [add_v,add_h,add_mul H V]
    refine ⟨Nat.add_le_add a.1 b.1,(Nat.add_le_add a.2 b.2).trans ?_⟩
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (more pos H V)

private theorem small (hd : 2≤d) (w : 0<H) (s : H<d)
    (p : Tree d d (d-1) (d+1) W H k l) :
    verticalSum d k l+d*(W/(d-1))≤H*(W/(d-1))+W := by
  have cap := (limits hd p).2
  rw [Nat.div_eq_of_lt s,zero_mul,horizontalSum] at cap
  have h := Nat.le_mul_of_pos_left k (show 0<d by omega)
  have v := Nat.le_mul_of_pos_left l (show 0<d-1 by omega)
  have high := Nat.div_mul_le_self W (d-1)
  have step : d-1+1=d := by omega
  rw [show k=0 by omega,show l=0 by omega,verticalSum,mul_zero,mul_zero,zero_add,zero_add]
  linarith only [high,congrArg (fun z => z*(W/(d-1))) step,
    Nat.le_mul_of_pos_left (W/(d-1)) w]

theorem uneven (hd : 2≤d) (p : Tree d d (d-1) (d+1) W H k l) :
    ¬d+1∣H → verticalSum d k l+d*(W/(d-1))≤H*(W/(d-1))+W := by
  have hp : 0<d-1 := by omega
  induction p with
  | empty W H =>
    intro odd
    have pos : 0<H := Nat.pos_of_ne_zero (by intro eq; rw [eq] at odd; exact odd (dvd_zero _))
    rcases le_or_gt d H with high|low
    · rw [verticalSum,mul_zero,mul_zero,zero_add,zero_add]
      exact (Nat.mul_le_mul_right _ high).trans (Nat.le_add_right _ _)
    · exact small hd pos low (.empty _ _)
  | hor =>
    intro _
    simp [verticalSum,add_comm]
  | ver => exact fun no => False.elim (no (dvd_refl _))
  | @beside W H U k l K L a b x y =>
    intro odd
    rcases le_or_gt d H with high|low
    · have moreSlots := more hp W U
      have e := Nat.mul_le_mul_left (H-d) moreSlots
      rw [Nat.sub_mul,Nat.sub_mul] at e
      have low₁ := Nat.mul_le_mul_right (W/(d-1)+U/(d-1)) high
      have low₂ := Nat.mul_le_mul_right ((W+U)/(d-1)) high
      have sum : d*((W+U)/(d-1))+H*(W/(d-1)+U/(d-1))≤
          H*((W+U)/(d-1))+d*(W/(d-1)+U/(d-1)) := by omega
      rw [add_v]
      linarith only [sum,x odd,y odd]
    · have pos : 0<H := Nat.pos_of_ne_zero (by intro eq; rw [eq] at odd; exact odd (dvd_zero _))
      exact small hd pos low (a.beside b)
  | @above W H V k l K L a b x y =>
    intro odd
    rw [add_v]
    by_cases t : d+1∣H
    · have z : ¬d+1∣V := fun f => odd (dvd_add t f)
      linarith only [(limits hd a).1,y z]
    · linarith only [x t,(limits hd b).1]

#print axioms limits
#print axioms uneven
end Tree
end PalletLoading.Support.Sampling.Profile.Stairs
