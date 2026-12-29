import FifteenStretch
import FifteenSample

/-! All dimensions can grow. Multiplication by d with one extra
unit per five old units preserves both coordinate separations and
the profile order. Integer division by d takes the walls back. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open Progression

variable {W H V U a b A B k l g d n : ℕ}

def Same (W a b U A B : ℕ) :=
  ∀ i j : ℕ, i*a+j*b≤W ↔ i*A+j*B≤U

theorem Same.swap (h : Same W a b U A B) : Same W b a U B A := by
  intro i j
  rw [add_comm,add_comm (i*B)]
  exact h j i

theorem Same.floor (h : Same W a b U A B) (ha : 0<a) (hA : 0<A) :
    W/a=U/A := by
  apply le_antisymm
  · apply (Nat.le_div_iff_mul_le hA).mpr
    simpa using (h (W/a) 0).mp (by simpa using Nat.div_mul_le_self W a)
  · apply (Nat.le_div_iff_mul_le ha).mpr
    simpa using (h (U/A) 0).mpr (by simpa using Nat.div_mul_le_self U A)

theorem Same.table (x : Same W a b U A B) (y : Same H a b V A B)
    (ha : 0<a) (hA : 0<A) :
    RealTable W H a b k l ↔ RealTable U V A B k l := by
  have left := x.floor ha hA
  have right := y.floor ha hA
  unfold Same at x y
  unfold RealTable RealDemand
  simp_rw [left,right,x,y]

def up (d x : ℕ) := x*d+x/5
def down (d x : ℕ) := x/d

private theorem floor_sum {z : ℕ} (hz : 0<z) (x y : ℕ) : x/z+y/z≤(x+y)/z := by
  rw [Nat.le_div_iff_mul_le hz,add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem outward (d : ℕ) : Stretch 3 5 (3*d) (5*d+1) (up d) := by
  refine ⟨le_rfl,le_rfl,?_⟩
  intro x y
  unfold up
  rw [add_mul]
  have := floor_sum (by decide : 0<5) x y
  omega

theorem inward (hd : 0<d) : Stretch (3*d) (5*d+1) 3 5 (down d) := by
  refine ⟨(Nat.le_div_iff_mul_le hd).mpr le_rfl,
    (Nat.le_div_iff_mul_le hd).mpr (Nat.le_add_right _ _),floor_sum hd⟩

theorem undo (h : W/5<d) : down d (up d W)=W := by
  have pos : 0<d := by omega
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    unfold up down
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
    omega
  · exact (Nat.le_div_iff_mul_le pos).mpr (Nat.le_add_right _ _)

theorem same (h : W/5<d) : Same W 3 5 (up d W) (3*d) (5*d+1) := by
  intro i j
  refine ⟨(outward d).profile,fun p => ?_⟩
  exact ((inward (by omega : 0<d)).profile p).trans_eq (undo h)

theorem scaling (hg : 0<g) (hd : 3*g<d) :
    ((RealTable (15*g*d+3*g) (13*d+2) (3*d) (5*d+1) k l ∧
      RealTable (15*g*d+3*g) (13*d+2) (5*d+1) (3*d) l k) ↔ Sampled g k l) ∧
    (RealSplit (15*g*d+3*g) (13*d+2) (3*d) (5*d+1) k l ↔
      RealSplit (15*g) 13 3 5 k l) ∧
    (Guillotine (15*g*d+3*g) (13*d+2) (3*d) (5*d+1) k l ↔
      Guillotine (15*g) 13 3 5 k l) := by
  have w : up d (15*g)=15*g*d+3*g := by unfold up; omega
  have h : up d 13=13*d+2 := rfl
  have hw : 15*g/5<d := by omega
  have hh : 13/5<d := by omega
  have x := same hw
  have y := same hh
  have back := inward (by omega : 0<d)
  rw [← w,← h]
  refine ⟨?_,⟨?_,(outward d).real⟩,⟨?_,(outward d).tree⟩⟩
  · unfold Sampled
    rw [x.table y (by decide) (by omega),x.swap.table y.swap (by decide) (by omega)]
  · intro p
    have z := back.real p
    rwa [undo hw,undo hh] at z
  · intro p
    have z := back.tree p
    rwa [undo hw,undo hh] at z

theorem scaled_grids (d : ℕ) {z : Fin n → Block}
    (p : Layout (15*g) 13 3 5 k l z) :
    ∃ z' : Fin n → Block, Layout (15*g*d+3*g) (13*d+2) (3*d) (5*d+1) k l z' := by
  have w : up d (15*g)=15*g*d+3*g := by unfold up; omega
  have h : up d 13=13*d+2 := rfl
  rw [← w,← h]
  exact ⟨_,(outward d).layout p⟩

#print axioms Same.table
#print axioms outward
#print axioms inward
#print axioms scaling
#print axioms scaled_grids
end PalletLoading.Support.Sampling.Profile.Fifteen
