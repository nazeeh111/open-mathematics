import FifteenGrid
import Mathlib.Tactic.FinCases

/-! Eight grids for the exceptional horizontal count at remainder
five. The parameters u and v add complete blocks on the left and
on the right of a 30 by 13 core. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open AxisChange Finset Progression

def cross (u v : ℕ) (i : Fin 8) : Block :=
  match i.val with
  | 0 => ⟨0,0,false,2+3*u,1⟩
  | 1 => ⟨15*u+10,0,true,5,1⟩
  | 2 => ⟨15*u+25,1,false,1+3*v,4⟩
  | 3 => ⟨0,3,true,2+5*u,1⟩
  | 4 => ⟨15*u+6,5,false,2,1⟩
  | 5 => ⟨15*u+16,5,true,3,1⟩
  | 6 => ⟨0,8,true,5+5*u,1⟩
  | _ => ⟨15*u+15,10,false,2,1⟩

set_option maxHeartbeats 1200000 in
theorem crossing (u v : ℕ) :
    Layout (15*(u+v+2)) 13 3 5 (10+3*u+12*v) (15+10*u) (cross u v) := by
  constructor
  · simp [Fin.sum_univ_succ,cross,Block.count]
    omega
  · simp [Fin.sum_univ_succ,cross,Block.count]
    omega
  · intro i
    fin_cases i <;> simp [cross,Block.right,Block.top,size] <;> omega
  · intro i j ne
    fin_cases i <;> fin_cases j <;>
      simp [cross,Apart,Block.right,Block.top,size] at ne ⊢ <;> omega

variable {q g k : ℕ}

theorem eight (pos : 0<q) (lt : q<g) (eq : k+9*q+5=12*g) :
    ∃ B : Fin 8 → Block, Layout (15*g) 13 3 5 k (10*q+5) B := by
  let u := q-1
  let v := g-q-1
  have width : u+v+2=g := by unfold u v; omega
  have hor : 10+3*u+12*v=k := by unfold u v; omega
  have ver : 15+10*u=10*q+5 := by unfold u; omega
  have t := crossing u v
  rw [width,hor,ver] at t
  exact ⟨_,t⟩

theorem exceptional (pos : 0<q) (lt : q<g) (eq : k+9*q+5=12*g) :
    RealSplit (15*g) 13 3 5 k (10*q+5) := by
  obtain ⟨_,p⟩ := eight pos lt eq
  exact p.sound

#print axioms crossing
#print axioms eight
#print axioms exceptional
end PalletLoading.Support.Sampling.Profile.Fifteen
