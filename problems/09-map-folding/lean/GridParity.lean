import HingeParity
import CutMinimum

/-! All maps produced by the general comparison compiler obey
the three-to-one rule at every interior vertex. No satisfiability
hypothesis enters the proof. -/
namespace ThreeRows.BlockParity
open Columns Lift Transmission CutMinimum

variable {f : Program} {x y : Cell} {r p k : Nat}

private theorem opposite_bit (h : coupled f x y p) :
    direction f x y p = !(direction f y x p) := by
  rcases h with h|h <;> simp only [(orients h).1,(orients h).2] <;> rfl

theorem square (hr : r < 2) (hc : k+1 < columns f) :
    (direction f (localCell f r k) (localCell f r (k+1)) (k%2) =
      direction f (localCell f (r+1) k) (localCell f (r+1) (k+1)) (k%2) ↔
      direction f (localCell f r k) (localCell f (r+1) k) (2+r) ≠
        direction f (localCell f r (k+1)) (localCell f (r+1) (k+1)) (2+r)) := by
  have h0 := Nat.lt_of_succ_lt hc
  have h1 : r < 3 := by omega
  have h2 : r+1 < 3 := by omega
  have p : k%2 < 2 := by omega
  rcases east h1 hc with h|h
  · have z := directed h p hr (global_local r h0).1
    simp only [southOf,below_local r h0,below_local r hc] at z
    rw [(orients h).1,eq_comm]
    exact z
  · have z := directed h p hr (global_local r hc).1
    simp only [southOf,below_local r h0,below_local r hc] at z
    rw [(orients h).2,opposite_bit (east h2 hc),ne_comm]
    simpa using z

private theorem checkerboard (a b c d e : Bool) (h : a = b ↔ c ≠ d) :
    ((e == a) = ((!e) == b) ↔ (e == c) ≠ ((!e) == d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

private theorem flip (r c : Nat) :
    ((r+1+c)%2 == 0) = !((r+c)%2 == 0) ∧
    ((r+(c+1))%2 == 0) = !((r+c)%2 == 0) := by
  by_cases e : (r+c)%2 = 0
  · simp [e,show (r+1+c)%2 = 1 by omega,show (r+(c+1))%2 = 1 by omega]
  · simp [show (r+c)%2 = 1 by omega,show (r+1+c)%2 = 0 by omega,
      show (r+(c+1))%2 = 0 by omega]

theorem admissible (f : Program) : Admissible (assignment f) := by
  intro r c
  have hc : c.val+1 < columns f := by omega
  have h := square r.isLt hc
  simp only [assignment,mountain,arrowBit,natural,atFace,Columns.even,left,right,
    show r.castSucc.val = r.val by rfl,Fin.val_succ,south_page r.isLt,east_page,(flip r.val c.val).1,
    (flip r.val c.val).2]
  exact checkerboard _ _ _ _ _ h

end ThreeRows.BlockParity
