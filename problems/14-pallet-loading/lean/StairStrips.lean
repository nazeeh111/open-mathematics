import StairQuota
import FifteenRealCuts

/-! Rectangular strip constructions in the original units. A full
block has width d times the short side. A strip has width one long
side. Each may be used with any multiplicity. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Fifteen

variable {a b H d g q e r k C i j m : ℕ}

private theorem xgrid (a b x y : ℕ) : Cuts a b (x*b) (y*a) (x*y) 0 := by
  simpa [mul_comm y x] using ((Cuts.hor (a:=a) (b:=b)).across x).up y

private theorem ygrid (a b x y : ℕ) : Cuts a b (x*a) (y*b) 0 (x*y) := by
  simpa [mul_comm y x] using ((Cuts.ver (a:=a) (b:=b)).across x).up y

private theorem multi (a : Scale d g) (C : ℕ)
    (fit : i*long d g+j*short d g≤H) :
    Cuts (short d g) (long d g) (C*long d g) H (C*j) (C*i) := by
  have le : short d g≤long d g := (Nat.le_add_right _ _).trans_eq a.shift
  have top := (ygrid (short d g) (long d g) C i).pad (Nat.mul_le_mul_left C le) le_rfl
  have grid := top.above (xgrid _ _ C j)
  rw [zero_add,add_zero] at grid
  exact grid.pad le_rfl fit

private theorem levels (a : Scale d g) (le : i≤d) :
    i*long d g+(d+1-i)*short d g≤board d g := by
  apply a.right_back
  unfold height
  linarith only [le,congrArg (fun z => z*d)
    (Nat.sub_add_cancel (show i≤d+1 by omega))]

private theorem pure_columns (a : Scale d g) (C : ℕ) :
    Cuts (short d g) (long d g) (C*long d g) (board d g) (C*(d+2)) 0 := by
  have fit := a.right_back 0 (d+2) (by unfold height; rw [zero_mul,zero_add,mul_comm])
  rw [zero_mul,zero_add] at fit
  exact (xgrid _ _ C (d+2)).pad le_rfl fit

theorem Scale.complete (a : Scale d g) :
    Cuts (short d g) (long d g) (d*short d g) (board d g) (d-1) (d*d) := by
  have w : (d-1)*long d g≤d*short d g := by have := a.ratio; omega
  have x := (xgrid (short d g) (long d g) (d-1) 1).pad w le_rfl
  simpa [board] using (ygrid _ _ d d).above x

theorem Scale.pure_block (a : Scale d g) :
    Cuts (short d g) (long d g) (d*short d g) (board d g) ((d-1)*(d+2)) 0 :=
  (pure_columns a _).pad (by have := a.ratio; omega) le_rfl

theorem Scale.residual (a : Scale d g) (hi : e<d) (hr : r<d) :
    ∃ K, Cuts (short d g) (long d g) (d*short d g) (board d g) K (d*e+r) ∧
      K+r=(d-1)*(d+1-e) := by
  let H := board d g-e*long d g
  have room : e*long d g≤board d g :=
    (Nat.mul_le_mul_right _ hi.le).trans (Nat.le_add_right _ _)
  have fit₀ : 0*long d g+(d+1-e)*short d g≤H := by
    have := levels a hi.le
    unfold H
    omega
  have fit₁ : 1*long d g+(d-e)*short d g≤H := by
    have h := levels a (show e+1≤d from hi)
    rw [add_mul,show d+1-(e+1)=d-e by omega] at h
    unfold H
    omega
  have top := (multi a r fit₁).beside (multi a (d-1-r) fit₀)
  rw [← add_mul,Nat.add_sub_of_le (by omega : r≤d-1),mul_one,mul_zero,add_zero] at top
  have w : (d-1)*long d g≤d*short d g := by have := a.ratio; omega
  have p := (ygrid (short d g) (long d g) d e).above (top.pad w le_rfl)
  rw [show e*long d g+H=board d g from Nat.add_sub_of_le room,zero_add] at p
  refine ⟨_,p,?_⟩
  have eq : d-e+1=d+1-e := by omega
  have width := Nat.sub_add_cancel (show r≤d-1 by omega)
  linarith only [congrArg (fun z => r*z) eq,congrArg (fun z => z*(d+1-e)) width]

/-- Replace m complete strips and at most one partial strip in an
otherwise horizontal rectangle. -/
theorem Scale.suffix (a : Scale d g) (hr : r<d) (space : m+bit r≤C) :
    ∃ K, Cuts (short d g) (long d g) (C*long d g) (board d g) K (m*d+r) ∧
      K+d*m+r+m+bit r=C*(d+2) := by
  have bitval : bit r*r=r := by
    unfold bit
    split
    · rename_i h; simp [h]
    · exact one_mul _
  have first := multi a m (levels a (le_refl d))
  have last := multi a (bit r) (levels a hr.le)
  have p := (first.beside last).beside (pure_columns a (C-(m+bit r)))
  rw [← add_mul,← add_mul,Nat.add_sub_of_le space,bitval,add_zero] at p
  refine ⟨_,p,?_⟩
  have remainder := congrArg (fun z => bit r*z) (Nat.sub_add_cancel (show r≤d+1 by omega))
  rw [show d+1-d=1 by omega,mul_one]
  linarith only [remainder,bitval,congrArg (fun z => z*(d+2)) (Nat.sub_add_cancel space)]

#print axioms Scale.complete
#print axioms Scale.pure_block
#print axioms Scale.residual
#print axioms Scale.suffix
end PalletLoading.Support.Sampling.Profile.Stairs
