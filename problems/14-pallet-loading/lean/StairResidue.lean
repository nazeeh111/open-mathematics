import StairRack
import StairArea

/-! In a full-height block every horizontal tile contributes once to
each row residue modulo d. If all unmarked rows are full, the deficits
of the marked rows are therefore congruent modulo d−1. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset

variable {d W H k l i j : ℕ}

private theorem residue_sum (z : Band) (hi : i<d) (fit : z.high d≤height d) :
    (∑ j ∈ range (d+2), z.load d (j*d+i))=z.mass := by
  have hd : 0<d := by omega
  let r := d-1-i
  have close : i+r+1=d := by unfold r; omega
  have less : (z.high d+r)/d≤d+2 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,mul_comm (d+2) d]
    unfold height at fit
    omega
  have eq : (range (d+2)).filter (fun j => z.low≤j*d+i ∧ j*d+i<z.high d)=
      Ico ((z.low+r)/d) ((z.high d+r)/d) := by
    ext j
    have a : (z.low+r)/d<j+1 ↔ z.low+r<(j+1)*d := Nat.div_lt_iff_lt_mul hd
    have b : j+1≤(z.high d+r)/d ↔ (j+1)*d≤z.high d+r := Nat.le_div_iff_mul_le hd
    rw [add_mul,one_mul] at a b
    have u : z.low≤j*d+i ↔ (z.low+r)/d≤j :=
      ⟨fun h => Nat.lt_succ_iff.mp (a.mpr (by omega)),fun h => by
        have := a.mp (Nat.lt_succ_iff.mpr h)
        omega⟩
    have v : j*d+i<z.high d ↔ j<(z.high d+r)/d :=
      ⟨fun h => b.mpr (by omega),fun h => by have := b.mp h; omega⟩
    simp only [mem_filter,mem_range,mem_Ico,u,v]
    omega
  have shift : (z.high d+r)/d=(z.low+r)/d+z.rows := by
    rw [Band.high,show z.low+z.rows*d+r=z.low+r+d*z.rows by ring,Nat.add_mul_div_left _ _ hd]
  unfold Band.load
  rw [← sum_filter,eq,sum_const,smul_eq_mul,Nat.card_Ico,shift,Nat.add_sub_cancel_left,
    Band.mass,mul_comm]

private theorem at_mark (d i : ℕ) : (i+1)*d+i=tick d i := by
  rw [tick_value]
  ring

private theorem unique (hi : i<d) (j : ℕ) : j*d+i ∈ marks d → j=i+1 := by
  intro h
  obtain ⟨m,mem,eq⟩ := mem_image.mp h
  have hm := mem_range.mp mem
  rw [← at_mark] at eq
  have mod := congrArg (fun x => x%d) eq
  dsimp only at mod
  rw [add_comm ((m+1)*d),add_comm (j*d),Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hm] at mod
  subst m
  exact Nat.eq_of_mul_eq_mul_right (show 0<d by omega) (by omega)

private theorem inside (hi : i<d) (hj : j ∈ range (d+2)) : j*d+i<height d := by
  have small := Nat.mul_le_mul_right d (mem_range.mp hj)
  rw [Nat.succ_mul,mul_comm (d+2)] at small
  unfold height
  omega

namespace Rack

def Regular (P : Rack d W H k l) : Prop :=
  H=height d →
  (∀ t<H, t ∉ marks d → P.cost t=W) →
  (∀ t<H, W<P.cost t+(d-1)) →
  ∀ t<H, P.cost t=W

private theorem balance (P : Rack d W (height d) k l)
    (full : ∀ t<height d, t ∉ marks d → P.cost t=W) (hi : i<d) :
    ∃ z : ℕ, d*k+(d-1)*z+(W-P.cost (tick d i))=(d+2)*W := by
  have horizontal : (∑ j ∈ range (d+2), active P.S P.B d (j*d+i))=k := by
    unfold active
    rw [sum_comm]
    exact (sum_congr rfl fun x hx => residue_sum (P.B x) hi (P.first x hx)).trans P.hor
  have holes : (∑ j ∈ range (d+2), (W-P.cost (j*d+i)))=W-P.cost (tick d i) := by
    rw [sum_eq_single_of_mem (i+1) (mem_range.mpr (by omega)),at_mark]
    intro j hj ne
    rw [full _ (inside hi hj) (fun h => ne (unique hi j h)),Nat.sub_self]
  refine ⟨∑ j ∈ range (d+2), active P.T P.B (d+1) (j*d+i),?_⟩
  have each (j : ℕ) : d*active P.S P.B d (j*d+i)+
      (d-1)*active P.T P.B (d+1) (j*d+i)+(W-P.cost (j*d+i))=W :=
    Nat.add_sub_of_le (P.limit _)
  have result := sum_congr (rfl : range (d+2)=range (d+2)) (fun j _ => each j)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,horizontal,holes,sum_const,
    smul_eq_mul,card_range] at result
  exact result

/-- One full marked row forces all of them to be full. -/
theorem propagate (P : Rack d W (height d) k l)
    (full : ∀ t<height d, t ∉ marks d → P.cost t=W)
    (near : ∀ t<height d, W<P.cost t+(d-1))
    (hit : ∃ t ∈ marks d, P.cost t=W) : ∀ t<height d, P.cost t=W := by
  obtain ⟨s,mem,eq⟩ := hit
  obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
  obtain ⟨r,a⟩ := P.balance full (mem_range.mp hj)
  rw [eq,Nat.sub_self,add_zero] at a
  intro t ht
  by_cases h : t ∈ marks d
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨z,b⟩ := P.balance full (mem_range.mp hi)
    have slack := near _ ht
    have cap : P.cost (tick d i)≤W := P.limit _
    rcases le_or_gt r z with le|lt
    · have := Nat.mul_le_mul_left (d-1) le
      omega
    · have := Nat.mul_le_mul_left (d-1) lt
      rw [Nat.mul_succ] at this
      omega
  exact full t ht h

#print axioms propagate
end Rack
end PalletLoading.Support.Sampling.Profile.Stairs
