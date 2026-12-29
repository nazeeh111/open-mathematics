import RAMData
import RAMGCD

/-! Compile the input, normalization, residue and fill tests into
the register language. The value lemmas do not require valid data. -/

namespace PalletLoading.Waste.RAM
open Lines

def number (x : ℕ) : N (digits x) :=
  Reg.input x (Nat.succ_pos _) (small_digits x)

def initial (W H a b n : ℕ) : R (inputBits W H a b n+1) :=
  (Reg.board (number W) (number H) (number a) (number b) (number n)).widen
    (by unfold inputBits; omega)

theorem initial_val (W H a b n : ℕ) :
    (initial W H a b n).val=Board.mk W H a b n := rfl

namespace Reg
variable {i j : ℕ}

def normalize (P : R i) : R (20*i+36) :=
  let g := P.a.gcd P.b
  let u := P.a.div g
  let v := P.b.div g
  (board (P.W.div g) (P.H.div g) (u.lo v) (u.hi v) P.n).widen (by omega)

theorem normalize_val (P : R i) :
    P.normalize.val=normal P.val.W P.val.H P.val.a P.val.b P.val.n := by
  simp only [normalize,widen_eq,board_val,div_val,lo_val,hi_val,gcd_val,
    W_val,H_val,a_val,b_val,n_val,normal]

def slack (P : R i) : N (5*i+9) :=
  ((P.W.mul P.H).minus (P.n.mul (P.a.mul P.b))).widen (by omega)

theorem slack_val (P : R i) : P.slack.val=Waste.slack P.val := rfl

def ready (P : R i) (K : N j) :=
  ((imm 0).ltN P.W).both (((imm 0).ltN P.H).both (((imm 0).ltN P.a).both
    ((P.a.leN P.b).both (((P.a.gcd P.b).eqN (imm 1)).both (((imm 0).ltN P.n).both
      ((P.W.mul P.H).eqN ((P.n.mul (P.a.mul P.b)).plus K)))))))

theorem ready_eq (P : R i) (K : N j) : (P.ready K).val=true ↔ P.val.Ok K.val := by
  simp only [ready,both_eq,lt_eq,le_eq,eq_eq,mul_val,plus_val,imm_val,gcd_val,
    W_val,H_val,a_val,b_val,n_val,Board.Ok,Nat.Coprime]

def barValue (w h m : N i) :=
  let x := w.modulo m
  let y := h.modulo m
  (x.mul y).lo ((m.minus x).mul (m.minus y))

theorem bar_val (w h m : N i) : (barValue w h m).val=bar w.val h.val m.val := rfl

def tested (P : R i) (K : N j) :=
  ((barValue P.W P.H P.a).leN K).both ((barValue P.W P.H P.b).leN K)

theorem tested_eq (P : R i) (K : N j) :
    (P.tested K).val=true ↔
    bar P.val.W P.val.H P.val.a≤K.val ∧ bar P.val.W P.val.H P.val.b≤K.val := by
  simp only [tested,both_eq,le_eq,bar_val,W_val,H_val,a_val,b_val]

def fill (a b H : N i) :=
  ((((H.toInt.mulZ (b.inverse a)).modZ b.toInt).unsigned).mul a).leN H

theorem fill_eq (a b H : N i) :
    (fill a b H).val=true ↔ filling a.val b.val H.val=true := by
  simp only [fill,le_eq,mul_val,unsigned_val,modZ_val,mulZ_val,inverse_val,
    toInt_val,filling,decide_eq_true_eq]

def perfectBoard (P : R i) :=
  ((fill P.a P.b P.W).both (fill P.a P.b P.H)).both
    (((P.a.dvdN P.W).either (P.a.dvdN P.H)).both
     ((P.b.dvdN P.W).either (P.b.dvdN P.H)))

theorem perfect_eq (P : R i) :
    P.perfectBoard.val=true ↔ perfect P.val.W P.val.H P.val.a P.val.b=true := by
  simp only [perfectBoard,both_eq,either_eq,dvd_eq,fill_eq,W_val,H_val,a_val,b_val,
    perfect,Bool.and_eq_true,decide_eq_true_eq]

def longBoard (P : R i) :=
  let v := P.a.mul P.b
  let x := P.W.div v
  let y := P.H.div v
  let t := (imm 30).mul P.a
  ((imm 3).leN x).both (((imm 3).leN y).both ((t.leN x).either (t.leN y)))

theorem long_eq (P : R i) : P.longBoard.val=true ↔ P.val.Long := by
  simp only [longBoard,both_eq,either_eq,le_eq,div_val,mul_val,imm_val,
    W_val,H_val,a_val,b_val,Board.Long]

def simple (P : R i) (K : N j) :=
  (P.a.eqN P.b).either (P.longBoard.both (P.tested K))

theorem simple_eq (P : R i) (K : N j) : (P.simple K).val=true ↔ P.val.Easy K.val := by
  simp only [simple,either_eq,both_eq,eq_eq,long_eq,tested_eq,a_val,b_val,Board.Easy]

#print axioms normalize_val
#print axioms ready_eq
#print axioms perfect_eq
#print axioms simple_eq
end Reg
end PalletLoading.Waste.RAM
