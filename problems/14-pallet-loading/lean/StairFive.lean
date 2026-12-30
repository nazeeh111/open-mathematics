import StairCheck
import StairExact
import Mathlib.Tactic.FinCases

/-! Five records for the sharp family. The first record covers the
long bottom grid, the middle three records form the moving part, and
the last record covers the fixed horizontal columns. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Stairs.Blueprint Fifteen

def steps (d g q e : ℕ) (i : Fin 5) : Run :=
  let a := short d g
  let b := long d g
  let x := d*(q-e)*a
  match i.val with
  | 0 => ⟨false,1,1,⟨0,0⟩,0,⟨(e+(d-1)*(q-e):ℕ),0⟩⟩
  | 1 => ⟨false,d,1,⟨(x+e*a:ℕ),(e*a:ℕ)⟩,b,⟨e,0⟩⟩
  | 2 => ⟨true,d,1,⟨0,0⟩,a,⟨(d*(q-e)+e:ℕ),e⟩⟩
  | 3 => ⟨true,d,1,⟨(x+e*b:ℕ),(e*a:ℕ)⟩,0,⟨(d*e:ℕ),-(e:ℤ)⟩⟩
  | _ => ⟨false,1,d+2,⟨(d*q*a+e*b:ℕ),0⟩,0,⟨fixedCols d g q e,0⟩⟩

variable {d g q e : ℕ}

theorem step_count (d g q e : ℕ) :
    (∑ i, (steps d g q e i).times)=3*d+2 := by
  simp [Fin.sum_univ_succ,steps]
  omega

def source {d : ℕ} : Index d → Fin 5 :=
  Sum.elim (fun i => if i.val=0 then 0 else 1)
    (Sum.elim (fun _ => 2) (Sum.elim (fun _ => 3) (fun _ => 4)))

structure Matches (r : Run) (b : ℕ) (i : ℤ) (B : Block) : Prop where
  turned : r.turned=B.turned
  rows : r.rows=B.rows
  x : r.x.eval i=B.x
  y : (r.bottom b).eval i=B.y
  cols : r.cols.eval i=B.cols
  pos : 0<B.cols

theorem Matches.bounds {r : Run} {a b W H : ℕ} {B : Block} {i : ℤ}
    (u : Matches r b i B) (v : B.right a b≤W ∧ B.top a b≤H) :
    r.bounds W H a b i=true := by
  rw [Run.bounds,decide_eq_true_eq,Run.right_val,Run.top_val,u.x,u.y,u.cols]
  unfold Run.width Run.high
  rw [u.turned,u.rows]
  refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,by exact_mod_cast u.pos,?_,?_⟩
  · exact_mod_cast (show B.x+B.cols*AxisChange.size a b B.turned≤W from v.1)
  · exact_mod_cast (show B.y+B.rows*AxisChange.size b a B.turned≤H from v.2)

theorem Matches.grid {r : Run} {b : ℕ} {B : Block} {i : ℤ} (u : Matches r b i B) :
    r.grid b i=B := by
  rw [Run.grid,u.x,u.y,u.cols,u.turned,u.rows]
  simp

theorem decoded (a : Parameters d g q e) (fit : e≤q) (i : Fin 5) (j : ℕ)
    (low : j<(steps d g q e i).times) :
    ∃ z : Index d, source z=i ∧
      Matches (steps d g q e i) (long d g) j (boxes d g q e z) := by
  have pos := a.pos
  have c := a.nonempty
  fin_cases i
  · have h : j=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ low)
    subst j
    refine ⟨.inl 0,by simp [source],rfl,rfl,?_,?_,?_,?_⟩ <;>
      simp [steps,boxes,row,Form.eval,Run.bottom]
    omega
  · have h : j<d := low
    refine ⟨.inl ⟨j+1,Nat.succ_lt_succ h⟩,by simp [source],rfl,rfl,?_,?_,?_,?_⟩
    all_goals simp [steps,boxes,row,edge,Form.eval,Run.bottom,pos] <;> ring
  · have h : j<d := low
    refine ⟨.inr (.inl ⟨j,h⟩),rfl,rfl,rfl,?_,?_,?_,?_⟩
    · simp [steps,boxes,left,Form.eval]
    · simp [steps,boxes,left,Form.eval,Run.bottom,add_comm]
    · simp [steps,boxes,left,Form.eval]
      ring
    · exact lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos j) pos) (Nat.le_add_left _ _)
  · have h : j<d := low
    refine ⟨.inr (.inr (.inl ⟨j,h⟩)),rfl,rfl,rfl,?_,?_,?_,?_⟩
    · simp [steps,boxes,right,edgeR,edge,Form.eval]
      ring
    · simp [steps,boxes,right,Form.eval,Run.bottom]
    · simp [steps,boxes,right,Form.eval,Nat.cast_sub h.le]
      ring
    · exact Nat.mul_pos (Nat.sub_pos_of_lt h) pos
  · have h : j=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ low)
    subst j
    refine ⟨.inr (.inr (.inr ())),rfl,rfl,rfl,?_,?_,?_,?_⟩
    · have u : base d g q e=d*q*short d g+e*long d g := by
        unfold base edgeR edge
        rw [← mul_add,Nat.sub_add_cancel fit]
      simp [steps,boxes,final,Form.eval,u]
    · simp [steps,boxes,final,Form.eval,Run.bottom]
    · simp [steps,boxes,final,Form.eval]
    · exact c

#print axioms step_count
#print axioms Matches.bounds
#print axioms Matches.grid
#print axioms decoded
end PalletLoading.Support.Sampling.Profile.Runs
