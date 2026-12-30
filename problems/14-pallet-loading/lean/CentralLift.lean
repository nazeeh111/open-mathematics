import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Arithmetic obstruction for the 19-by-(19d+2) family.
The input of this module is a family of lifted walks. Extracting walks
from an actual packing is a separate geometric step. -/
namespace PalletLoading.Central.Lift
open Finset

def length (d : ℕ) : ℤ := 19*(d:ℤ)+2
def cost (s : ℤ) : ℕ := if 11≤s ∧ s≤18 then 1 else 0

/-- State coordinates are position, current special interval number,
net signed unit count, number of dirty units and number of charged
artificial units. Increasing the interval number does not move the walk. -/
inductive Walk (d w : ℕ) : ℤ → ℤ → ℤ → ℕ → ℕ → Prop where
  | start : Walk d w 0 1 0 0 0
  | tile {x i t D C} : Walk d w x i t D C → Walk d w (x+19) i t D C
  | advance {x i t D C} : Walk d w x i t D C → Walk d w x (i+1) t D C
  | forward {x i t D C} :
      Walk d w x i t D C → Walk d w (x+1) i (t+1) (D+1) C
  | backward {x i t D C} :
      Walk d w x i t D C → Walk d w (x-1) i (t-1) (D+1) C
  | unit {x i t D C s} :
      Walk d w x i t D C → 1≤i → i<(w:ℤ) → 0≤s → s<30 →
      x=i*length d-30+s → Walk d w (x+1) i (t+1) D (C+cost s)

variable {d w D C v u m : ℕ} {x i t : ℤ}

theorem position (p : Walk d w x i t D C) : ∃ r : ℤ, x=t+19*r := by
  induction p with
  | start => exact ⟨0,by decide⟩
  | tile _ ih =>
    obtain ⟨r,h⟩ := ih
    exact ⟨r+1,by omega⟩
  | advance _ ih => exact ih
  | forward _ ih | backward _ ih | unit _ _ _ _ _ _ ih =>
    obtain ⟨r,h⟩ := ih
    exact ⟨r,by omega⟩

theorem signed (p : Walk d w x i t D C) : -(D:ℤ)≤t ∧ (w=1 → C=0) := by
  induction p <;> omega

private theorem forced {s : ℤ} (p : Walk d w x i t D C)
    (lo : 0≤s) (hi : s<30) (atS : x=i*length d-30+s)
    (a : 0≤t-2*i) (b : t-2*i<8) : cost s=1 := by
  obtain ⟨r,h⟩ := position p
  unfold length at atS
  have e : s=11+t-2*i+19*(r+1-i*d) := by linarith only [h,atS]
  unfold cost
  split <;> omega

/-- Clip the level to the eight central offsets. Its only upward
increments are paid for by dirty steps or charged artificial steps. -/
def credit (i t : ℤ) : ℤ := max 0 (min 8 (t-2*i))

theorem budget (p : Walk d w x i t D C) : credit i t≤(D:ℤ)+C := by
  unfold credit
  induction p with
  | start | tile | advance | forward | backward => omega
  | @unit x i t D C s path _ _ lo hi atS ih =>
    by_cases interval : 0≤t-2*i ∧ t-2*i<8
    · rw [forced path lo hi atS interval.1 interval.2]
      omega
    · omega

def Complete (d v m C : ℕ) :=
  ∃ (w D : ℕ) (i t : ℤ), 1≤w ∧ w≤v ∧ D≤m ∧ i≤(w:ℤ) ∧
    Walk d w ((w:ℤ)*length d-30) i t D C

theorem end_units (p : Walk d w ((w:ℤ)*length d-30) i t D C)
    (costBound : w+D≤5) : 2*(w:ℤ)+8≤t := by
  obtain ⟨r,h⟩ := position p
  have lo := (signed p).1
  unfold length at h
  have e : t=2*(w:ℤ)+8+19*((w:ℤ)*d-r-2) := by linarith only [h]
  omega

theorem central_hits (p : Complete d v m C) (bounded : v+m≤5) :
    2≤v ∧ 8≤m+C := by
  obtain ⟨w,D,i,t,hw,hv,hd,hi,path⟩ := p
  have e := end_units path (by omega)
  have f := budget path
  have z := (signed path).2
  unfold credit at f
  omega

theorem shortage (total : 2*u+v+m≤5) (more : 2≤v) :
    8*(4-u)<(7-u*v)*(8-m) := by
  have hu : u≤1 := by omega
  have hv : v≤5 := by omega
  interval_cases u <;> interval_cases v <;> omega

/-- No collection of the required size can satisfy the aggregate
upper bound on the supply at the central positions. -/
theorem obstruction (total : 2*u+v+m≤5) (pos : 1≤v)
    (hits : Fin (7-u*v) → ℕ) (paths : ∀ j, Complete d v m (hits j)) :
    8*(4-u)<∑ j,hits j := by
  have hu : u≤2 := by omega
  have hv : v≤5 := by omega
  have enough : 0<7-u*v := by interval_cases u <;> omega
  have more := (central_hits (paths ⟨0,enough⟩) (by omega)).1
  have each (j : Fin (7-u*v)) : 8-m≤hits j := by
    have h := (central_hits (paths j) (by omega)).2
    omega
  have s : (∑ _j : Fin (7-u*v), (8-m))≤∑ j,hits j := sum_le_sum fun j _ => each j
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at s
  exact (shortage total more).trans_le s

#print axioms position
#print axioms end_units
#print axioms budget
#print axioms central_hits
#print axioms obstruction
end PalletLoading.Central.Lift
