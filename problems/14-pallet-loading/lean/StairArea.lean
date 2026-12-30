import StairOrder

/-! Row sums for a projected family of grids. Each vertical tile
meets exactly one marked row. If all cells missed by the grids are
accounted for there, every other row is full. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset

variable {ι : Type} {d W u v k l : ℕ} {S T : Finset ι} {B : ι → Band}

def marks (d : ℕ) := (range d).image (tick d)

theorem mark_card (d : ℕ) : (marks d).card=d := by
  rw [marks,card_image_of_injective _ (inject_start d),card_range]

theorem mark_room (d : ℕ) {i : ℕ} (h : i<d) :
    d≤tick d i ∧ tick d i+1<height d := by
  have hi := Nat.mul_le_mul_right (d+1) (show i+1≤d from h)
  have e : height d=d*(d+1)+d := by unfold height; ring
  constructor
  · rw [tick_value]
    omega
  · rw [tick_add]
    omega

theorem marks_sub (d : ℕ) : marks d ⊆ range (height d) := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact mem_range.mpr (lt_trans (Nat.lt_succ_self _) (mark_room d (mem_range.mp hi)).2)

private theorem mark_off {t : ℕ} (bad : t%(d+1)≠d) : t ∉ marks d := by
  intro h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  exact bad (e ▸ tick_mod d i)

theorem adjacent (hd : 0<d) {i : ℕ} (h : i<d) :
    tick d i-1 ∈ range (height d) ∧ tick d i-1 ∉ marks d ∧
    tick d i+1 ∈ range (height d) ∧ tick d i+1 ∉ marks d := by
  have room := mark_room d h
  refine ⟨mem_range.mpr (by omega),mark_off ?_,mem_range.mpr room.2,mark_off ?_⟩
  · rw [tick_value,show i*(d+1)+d-1=d-1+i*(d+1) by omega,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : d-1<d+1)]
    omega
  · rw [tick_add,Nat.mul_mod_left]
    omega

theorem area_total {s : ℕ} (fit : ∀ i ∈ S, (B i).high s≤height d)
    (count : (∑ i ∈ S, (B i).mass)=k) :
    (∑ t ∈ range (height d), active S B s t)=k*s := by
  unfold active
  rw [sum_comm,sum_congr rfl (fun i hi => Band.area (fit i hi)),← sum_mul,count]

theorem Trace.marked (p : Trace W d u v k l S T B) :
    (∑ t ∈ marks d, active T B (d+1) t)=l := by
  unfold marks active
  rw [sum_image (inject_start d).injOn,sum_comm]
  exact (sum_congr rfl (fun i h => (B i).marked d (p.insideV i h))).trans p.ver

def missing (S T : Finset ι) (B : ι → Band) (W d u v t : ℕ) :=
  W-(u*active S B d t+v*active T B (d+1) t)

theorem Trace.balance (p : Trace W d u v k l S T B) (t : ℕ) :
    u*active S B d t+v*active T B (d+1) t+missing S T B W d u v t=W :=
  Nat.add_sub_of_le (p.capacity t)

theorem Trace.full {c : ℕ} (p : Trace W d u v k l S T B)
    (cost : u*k+v*l=(d+1)*W+u*c)
    (limited : ∀ t ∈ marks d, active S B d t=c)
    {t : ℕ} (inside : t ∈ range (height d)) (off : t ∉ marks d) :
    u*active S B d t+v*active T B (d+1) t=W := by
  have sum (U : Finset ℕ) :
      u*(∑ j ∈ U, active S B d j)+v*(∑ j ∈ U, active T B (d+1) j)+
      (∑ j ∈ U, missing S T B W d u v j)=U.card*W := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,
      sum_congr rfl (fun i _ => p.balance i),sum_const,smul_eq_mul]
  have subtotal := sum (marks d)
  rw [p.marked,sum_congr rfl limited,sum_const,smul_eq_mul,mark_card] at subtotal
  have gross := sum (range (height d))
  rw [area_total p.insideH p.hor,area_total p.insideV p.ver,card_range] at gross
  have sub : insert t (marks d)⊆range (height d) := insert_subset inside (marks_sub d)
  have save := sum_le_sum_of_subset (f:=missing S T B W d u v) sub
  rw [sum_insert off] at save
  unfold height at gross save
  linarith only [save,gross,subtotal,p.balance t,congrArg (fun z => d*z) cost,
    Nat.zero_le (missing S T B W d u v t)]

#print axioms Trace.marked
#print axioms Trace.full
end PalletLoading.Support.Sampling.Profile.Stairs
