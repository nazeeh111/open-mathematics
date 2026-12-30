import RAMTests

/-! Integer arithmetic for the wall-shortening branch. This circuit
computes the period quotient, the retained length and the reduced
count by fixed expressions, without looping over the periods. -/

namespace PalletLoading.Waste.RAM.Reg
open Relay

variable {i j : ℕ}

def duration (P : R i) :=
  let m := (P.H.div P.a).plus P.b
  let q := P.H.div (P.a.mul P.b)
  let d := ((imm 4).mul m).plus (imm 4)
  (imm 2).mul (((imm 2).mul m).plus (q.mul d))

theorem duration_val (P : R i) :
    P.duration.val=Parallel.duration P.val.a P.val.b P.val.H := rfl

def removed (P : R i) (K : N j) :=
  let retain := (K.plus (imm 1)).mul (P.duration.plus (imm 6))
  (P.W.div (P.a.mul P.b)).minus retain

theorem removed_val (P : R i) (K : N j) :
    (P.removed K).val=periods P.val.W P.val.H P.val.a P.val.b K.val := rfl

def after (P : R i) (K : N j) :=
  let r := P.removed K
  let w := P.W.minus (r.mul (P.a.mul P.b))
  let t := P.n.minus (r.mul P.H)
  board w P.H P.a P.b t

theorem after_val (P : R i) (K : N j) :
    (P.after K).val=⟨reducedWidth P.val.W P.val.H P.val.a P.val.b K.val,
      P.val.H,P.val.a,P.val.b,
      reducedCount P.val.W P.val.H P.val.a P.val.b P.val.n K.val⟩ := rfl

def cut (P : R i) (K : N j) : O (1000*(i+j+1)) :=
  let thin := ((P.removed K).eqN (imm 0)).either (fill P.a P.b P.H)
  let small := thin.select (P.after K).search no
  let tall := ((imm 3).mul (P.a.mul P.b)).leN P.H
  let middle := P.longBoard.select no (tall.select P.search small)
  ((P.simple K).select yes middle).widen (by omega)

theorem cut_val (P : R i) (K : N j) : (P.cut K).val=P.val.cut K.val := by
  simp only [cut,widen_eq,select_eq,simple_eq,long_eq,le_eq,either_eq,eq_eq,
    fill_eq,after_val,search_val,removed_val,mul_val,imm_val,a_val,b_val,H_val,Board.cut]
  rfl

#print axioms duration_val
#print axioms after_val
#print axioms cut_val
end PalletLoading.Waste.RAM.Reg
