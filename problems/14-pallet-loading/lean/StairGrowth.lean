import StairPackets
import ProfileProjection

/-! Binary size in digits. Include both prescribed counts. For any
fixed polynomial bound and input-length threshold there is a larger
instance on which both the minimum grid count and the loss under
full cuts exceed the polynomial. Five run records still suffice. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open AxisChange Progression Stairs Fifteen

def digits (n : ℕ) := n.log2+1

def inputSize (W H a b k l : ℕ) :=
  digits W+digits H+digits a+digits b+digits k+digits l

private theorem square_bound (r : ℕ) (h : 4≤r) : r^2≤2^r := by
  induction r,h using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ (2:ℕ)]
    linarith only [ih,h,Nat.mul_le_mul_left r h]

private theorem grows (n : ℕ) : n<2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

theorem exponential (C u threshold : ℕ) :
    ∃ n : ℕ, threshold≤n ∧ C*(6*(4*n+6))^u<2^n := by
  let r := 2*u+C+threshold+8
  let n := 2^r
  have rlarge : 2*u+C+8≤r := by unfold r; omega
  have nlarge : r<n := grows r
  have bound : 6*(4*n+6)≤2^(6+r) := by
    rw [pow_add,show (2:ℕ)^6=64 by decide]
    change 6*(4*n+6)≤64*n
    omega
  have index : C+(6+r)*u≤n := by
    apply le_trans _ (square_bound r (by omega))
    have x := Nat.mul_le_mul_right r (show 2*u+C≤r by omega)
    have y := Nat.mul_le_mul_right u (show 6≤r by omega)
    have z := Nat.le_mul_of_pos_right C (show 0<r by omega)
    linarith only [x,y,z]
  refine ⟨n,by unfold r at nlarge; omega,?_⟩
  calc
    _ ≤ C*(2^(6+r))^u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ < 2^C*(2^(6+r))^u := Nat.mul_lt_mul_of_pos_right (grows C) (by positivity)
    _ = 2^(C+(6+r)*u) := by rw [pow_add (2:ℕ) C, pow_mul]
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) index

private theorem pure_vertical {W H a b k l : ℕ} (ha : 0<a) (hb : 0<b)
    (p : RealSplit W H a b k l) : Guillotine W H a b 0 l := by
  obtain ⟨_,_,f⟩ := (p.tables ha hb).1.first
  have cap := vertical_bound ha hb f.left
  have lay : GridPlan a b (W/a*a) (H/b*b) 1 0 (W/a*(H/b)) := GridPlan.grid true _ _
  have cut := Cuts.of_grid (lay.pad (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))
  exact guillotine_iff.mpr (cut.keep le_rfl cap)

private theorem short {n x : ℕ} (h : x<2^n) (pos : 0<x) : digits x≤n :=
  (Nat.log2_lt pos.ne').mpr h

theorem no_polynomial (C u threshold : ℕ) :
    ∃ W H a b k l M : ℕ,
      let N := inputSize W H a b k l
      0<a ∧ a<b ∧ b≤W ∧ b≤H ∧ 0<k ∧ 0<l ∧ threshold<N ∧
      (∃ R : Fin 5 → Run, (∀ i, Run.Bounded W H (R i)) ∧
        check W H a b k l R=true ∧ (∑ i, (R i).times)=M) ∧
      C*N^u<M ∧ Minimum W H a b k l M ∧
      (∀ K, RealSplit W H a b K l ↔ K≤k) ∧
      Guillotine W H a b 0 l ∧
      (∀ K, Guillotine W H a b K l → K+C*N^u<k) ∧
      (∀ t, RealPacks W H a b t ↔ t≤k+l+1) := by
  obtain ⟨n,low,gain⟩ := exponential C u threshold
  obtain ⟨W,H,a,b,k,l,M,⟨ha,ab,x,y,w,h,hk,hl,c⟩,records,high,grids,f,g,total⟩ :=
    simultaneous n
  have hb := ha.trans ab
  have empty := pure_vertical ha hb (f k |>.mpr le_rfl)
  have large := (g 0).mp empty
  have size : n<digits k := by
    unfold digits
    apply lt_of_not_ge
    intro bad
    have small := (Nat.log2_lt hk.ne').mp (show k.log2<n by omega)
    omega
  have d₁ := short w (hb.trans_le x)
  have d₂ := short h (hb.trans_le y)
  have d₃ := short ((ab.trans_le x).trans w) ha
  have d₄ := short (x.trans_lt w) hb
  have d₅ := short (show k<2^(4*n+6) by omega) hk
  have d₆ := short (show l<2^(4*n+6) by omega) hl
  let N := inputSize W H a b k l
  have upper : N≤6*(4*n+6) := by unfold N inputSize; omega
  have below : threshold<N := by unfold N inputSize; omega
  have extra : C*N^u<2^n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)).trans_lt gain
  refine ⟨W,H,a,b,k,l,M,ha,ab,x,y,hk,hl,below,records,extra.trans high,grids,f,empty,?_,total⟩
  intro K h
  exact (Nat.add_lt_add_left extra K).trans_le ((g K).mp h)

#print axioms exponential
#print axioms no_polynomial
end PalletLoading.Support.Sampling.Profile.Runs
