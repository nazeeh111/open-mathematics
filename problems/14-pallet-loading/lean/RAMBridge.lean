import RAMStair
import RAMGCD
import RAMData

/-! Register implementation of the side reduction. The arithmetic
circuit computes all target fields, including the second Bézout
coefficient. Both the small-side and the interval cases are charged. -/

namespace PalletLoading.Waste.RAM

abbrev G := Reg Gap

theorem gap_mag (z : Gap) :
    mag z=max (max z.l.natAbs z.q.natAbs) (max z.h.natAbs z.r.natAbs) := rfl

namespace Reg

variable {i j k : ℕ}

def interval (K : N i) (x y : N j) : G (i+j+(j+j+1)+1) :=
  let A := x.inverse y
  let z := Stair.compute K.val x.val A.val
  let r := (K.pair x).pair A
  have p : 0<i+j+(j+j+1) := r.pos
  have suitable : 2*K.val<x.val → 0≤A.val ∧ A.val≤x.val := by
    intro gt
    have pos : 0<(x.val:ℤ) := by omega
    rw [show A.val=inv x.val y.val from inverse_val _ _]
    exact ⟨Int.emod_nonneg _ pos.ne',(Int.emod_lt_of_pos _ pos).le⟩
  have ok := Stair.compute_bounds (K:=K.val) (a:=x.val) (A:=A.val) p
    (K.out.up (by omega)) (x.out.up (by omega)) (A.out.up (by omega)) suitable
  r.block z.1 z.2 ok.1 ok.2.1 ok.2.2

theorem interval_val (K : N i) (x y : N j) :
    (interval K x y).val=Gap.find K.val x.val y.val := by
  change (Stair.compute K.val x.val (x.inverse y).val).1=_
  rw [inverse_val,Stair.compute_val]

def L (z : G i) : Z (i+1) := z.field z.val.l (by rw [int_mag,gap_mag]; omega)
def Q (z : G i) : Z (i+1) := z.field z.val.q (by rw [int_mag,gap_mag]; omega)
def U (z : G i) : Z (i+1) := z.field z.val.h (by rw [int_mag,gap_mag]; omega)
def V (z : G i) : Z (i+1) := z.field z.val.r (by rw [int_mag,gap_mag]; omega)

def sides (K : N i) (x y : N j) (z : G k) : T (100*(i+j+k+1)) :=
  let twice := (imm 2).mul K
  let t := (y.toInt.subZ (twice.plus (imm 1)).toInt).divZ x.toInt
  let c := (y.toInt.subZ (t.mulZ x.toInt)).unsigned
  let u := x.inverse y
  let v := (x.companion y).subZ (t.mulZ u)
  let low := target x c u v
  let high := target (z.Q.addZ z.V).unsigned
    ((((imm 2).toInt.mulZ z.Q).addZ z.V).unsigned)
    (z.L.addZ z.U) (((imm 2).toInt.mulZ z.L).addZ z.U)
  ((x.leN twice).select low high).widen (by omega)

theorem sides_val (K : N i) (x y : N j) (z : G k) :
    (sides K x y z).val=z.val.target K.val x.val y.val := by
  simp only [sides,widen_eq,select_eq,le_eq,target_val,unsigned_val,mulZ_val,
    divZ_val,subZ_val,addZ_val,toInt_val,mul_val,plus_val,imm_val,
    inverse_val,companion_val,Gap.target,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
    Nat.cast_ofNat]
  rfl

def mark (K : N i) (m w : N j) :=
  let c := w.modulo m
  (c.leN K).select c.toInt (c.toInt.subZ m.toInt)

theorem mark_val (K : N i) (m w : N j) : (mark K m w).val=center K.val m.val w.val := by
  simp only [mark,select_eq,le_eq,mod_val,toInt_val,subZ_val,center]

def wall (K : N i) (a b w : N j) (t : T k) : N (180*(i+j+1)+3*k) :=
  let x := mark K a w
  let y := mark K b w
  let base := (x.subZ y).mulZ (a.inverse b)
  let index := ((w.toInt.subZ y).subZ (b.toInt.mulZ base)).divZ (a.toInt.mulZ b.toInt)
  let level := ((x.subZ y).mulZ t.C).addZ (index.mulZ t.c.toInt)
  (y.addZ (t.d.toInt.mulZ level)).unsigned.widen (by omega)

theorem wall_val (K : N i) (a b w : N j) (t : T k) :
    (wall K a b w t).val=((Axis.choose K.val a.val b.val w.val).image
      a.val b.val w.val t.val).toNat := by
  simp only [wall,widen_eq,unsigned_val,addZ_val,mulZ_val,toInt_val,c_val,d_val,
    C_val,subZ_val,divZ_val,mark_val,inverse_val,Axis.choose,Axis.image,Axis.index,Waste.pair]

def convertBoard (P : R i) (K : N j) : R (24000*(i+j+1)) :=
  let g := interval K P.a P.b
  let t := sides K P.a P.b g
  let x := wall K P.a P.b P.W t
  let y := wall K P.a P.b P.H t
  let n := ((x.mul y).minus K).div (t.c.mul t.d)
  let fresh := board x y t.c t.d n
  ((P.b.leN ((imm 2).mul K)).select P fresh).widen (by
    have := P.pos
    have := K.pos
    omega)

theorem change_val (P : R i) (K : N j) :
    (P.convertBoard K).val=(Plan.choose P.val K.val).result P.val K.val := by
  simp only [convertBoard,widen_eq,select_eq,le_eq,mul_val,imm_val,b_val,board_val,
    minus_val,div_val,c_val,d_val,wall_val,sides_val,interval_val,
    a_val,W_val,H_val,Plan.choose,Plan.result]
  split <;> rfl

#print axioms interval_val
#print axioms sides_val
#print axioms wall_val
#print axioms change_val
end Reg
end PalletLoading.Waste.RAM
