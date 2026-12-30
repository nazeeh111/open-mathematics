import StairParameters
import FifteenGrid

/-! Five descriptions of the grid families. Each moving horizontal
row is accompanied by two vertical rows. The first horizontal row
absorbs the complete blocks on the left, and the fixed columns on
the right form one grid. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs.Blueprint
open AxisChange Fifteen

def edge (d g q e i : ℕ) := (d*(q-e)+i*e)*short d g
def edgeR (d g q e i : ℕ) := edge d g q e i+e*long d g
def base (d g q e : ℕ) := edgeR d g q e d

def row (d g q e i : ℕ) : Block :=
  ⟨if i=0 then 0 else edge d g q e i,i*long d g,false,
    e+(if i=0 then (d-1)*(q-e) else 0),1⟩

def left (d g q e i : ℕ) : Block :=
  ⟨0,i*long d g+short d g,true,d*(q-e)+(i+1)*e,1⟩

def right (d g q e i : ℕ) : Block :=
  ⟨edgeR d g q e i,i*long d g,true,(d-i)*e,1⟩

def final (d g q e : ℕ) : Block :=
  ⟨base d g q e,0,false,fixedCols d g q e,d+2⟩

variable {d g q e i j : ℕ}

theorem edge_mono (d g q e : ℕ) (le : i≤j) :
    edge d g q e i≤edge d g q e j := by
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

theorem edgeR_mono (d g q e : ℕ) (le : i≤j) :
    edgeR d g q e i≤edgeR d g q e j :=
  Nat.add_le_add_right (edge_mono d g q e le) _

theorem order (p : Parameters d g q e) : short d g≤long d g :=
  (Nat.le_add_right _ _).trans_eq p.toScale.shift

theorem next (p : Parameters d g q e) (i : ℕ) :
    edge d g q e (i+1)≤edgeR d g q e i := by
  unfold edgeR edge
  linarith only [Nat.mul_le_mul_left e (order p)]

theorem row_width (p : Parameters d g q e) (i : ℕ) :
    (row d g q e i).right (short d g) (long d g)≤edgeR d g q e i := by
  by_cases z : i=0
  · subst i
    simp only [row,Block.right,size,Bool.false_eq_true,if_false,if_true,zero_add,
      edgeR,edge,zero_mul,add_zero]
    linarith only [Nat.mul_le_mul_right (q-e) p.toScale.ratio.ge,Nat.zero_le (q-e),
      congrArg (fun u => u*(q-e)) p.toScale.ratio]
  · simp [row,Block.right,size,z,edgeR]

theorem row_height (d g q e i : ℕ) :
    (row d g q e i).top (short d g) (long d g)=i*long d g+short d g := by
  simp [row,Block.top,size]

theorem left_width (d g q e i : ℕ) :
    (left d g q e i).right (short d g) (long d g)=edge d g q e (i+1) := by
  simp [left,Block.right,size,edge]

theorem left_height (d g q e i : ℕ) :
    (left d g q e i).top (short d g) (long d g)=(i+1)*long d g+short d g := by
  simp [left,Block.top,size]; ring

theorem right_width (le : i≤d) (g q e : ℕ) :
    (right d g q e i).right (short d g) (long d g)=base d g q e := by
  simp only [right,Block.right,size,if_true,base,edgeR,edge]
  linarith only [congrArg (fun t => t*e*short d g) (Nat.add_sub_of_le le)]

theorem right_height (d g q e i : ℕ) :
    (right d g q e i).top (short d g) (long d g)=(i+1)*long d g := by
  simp [right,Block.top,size,add_mul]

theorem final_width (p : Parameters d g q e) (fit : e≤q) :
    (final d g q e).right (short d g) (long d g)≤width d g := by
  have eq : fixedCols d g q e+e=(d-1)*(g-q) := Nat.sub_add_cancel p.space.le
  have product := congrArg (fun z => z*long d g) eq
  have reserve := congrArg (fun z => z*(g-q)) p.toScale.ratio
  have cut := congrArg (fun z => d*z*short d g) (Nat.sub_add_cancel fit)
  have all := congrArg (fun z => d*z*short d g) (Nat.sub_add_cancel p.room.le)
  simp only [final,Block.right,size,Bool.false_eq_true,if_false,base,edgeR,edge,width]
  linarith only [product,reserve,cut,all,Nat.zero_le (g-q)]

theorem final_height (p : Parameters d g q e) :
    (final d g q e).top (short d g) (long d g)≤board d g := by
  have f := p.toScale.right_back 0 (d+2) (by
    unfold height
    rw [zero_mul,zero_add,mul_comm])
  simpa [final,Block.top,size] using f

theorem base_bound (p : Parameters d g q e) (fit : e≤q) : base d g q e≤width d g :=
  (Nat.le_add_right _ _).trans (final_width p fit)

#print axioms row_width
#print axioms final_width
#print axioms final_height
end PalletLoading.Support.Sampling.Profile.Stairs.Blueprint
