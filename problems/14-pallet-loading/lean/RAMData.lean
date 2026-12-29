import RAMOps

/-! Data movement for the arithmetic circuit. A board, an outcome
and a target consist of a fixed number of scalar wires. -/

namespace PalletLoading.Waste.RAM

instance : Width Board := ⟨fun p => max (max (max p.W p.H) (max p.a p.b)) p.n⟩
instance : Width Target := ⟨fun t => max (max t.c t.d) (max t.C.natAbs t.D.natAbs)⟩
instance : Width Outcome := ⟨fun r => match r with
  | .yes => 0
  | .no => 0
  | .search p => mag p⟩

abbrev R := Reg Board
abbrev T := Reg Target
abbrev O := Reg Outcome

variable {i j k l m : ℕ} {α β : Type} [Width α] [Width β]

theorem board_mag (p : Board) : mag p=max (max (max p.W p.H) (max p.a p.b)) p.n := rfl
theorem target_mag (t : Target) : mag t=max (max t.c t.d) (max t.C.natAbs t.D.natAbs) := rfl
theorem nat_mag (x : ℕ) : mag x=x := rfl
theorem int_mag (x : ℤ) : mag x=x.natAbs := rfl

namespace Reg

def field (x : Reg α i) (y : β) (h : mag y≤mag x.val) : Reg β (i+1) :=
  x.op y ((x.out.down h).up (by omega))

def board (w : N i) (h : N j) (a : N k) (b : N l) (n : N m) :=
  (((w.pair h).pair (a.pair b)).pair n).field (Board.mk w.val h.val a.val b.val n.val) le_rfl

def target (c : N i) (d : N j) (u : Z k) (v : Z l) :=
  ((c.pair d).pair (u.pair v)).field (Target.mk c.val d.val u.val v.val) le_rfl

def W (p : R i) : N (i+1) := p.field p.val.W (by rw [nat_mag,board_mag]; omega)
def H (p : R i) : N (i+1) := p.field p.val.H (by rw [nat_mag,board_mag]; omega)
def a (p : R i) : N (i+1) := p.field p.val.a (by rw [nat_mag,board_mag]; omega)
def b (p : R i) : N (i+1) := p.field p.val.b (by rw [nat_mag,board_mag]; omega)
def n (p : R i) : N (i+1) := p.field p.val.n (by rw [nat_mag,board_mag]; omega)

def c (p : T i) : N (i+1) := p.field p.val.c (by rw [nat_mag,target_mag]; omega)
def d (p : T i) : N (i+1) := p.field p.val.d (by rw [nat_mag,target_mag]; omega)
def C (p : T i) : Z (i+1) := p.field p.val.C (by rw [int_mag,target_mag]; omega)
def D (p : T i) : Z (i+1) := p.field p.val.D (by rw [int_mag,target_mag]; omega)

def yes : O 1 := Reg.input Outcome.yes (by decide) (nil_fit _)
def no : O 1 := Reg.input Outcome.no (by decide) (nil_fit _)
def search (p : R i) : O (i+1) := p.field (Outcome.search p.val) le_rfl

def sort (p : R i) := board (p.W.hi p.H) (p.W.lo p.H) p.a p.b p.n

theorem board_val (w : N i) (h : N j) (a : N k) (b : N l) (n : N m) :
    (board w h a b n).val=Board.mk w.val h.val a.val b.val n.val := rfl

theorem target_val (c : N i) (d : N j) (u : Z k) (v : Z l) :
    (target c d u v).val=Target.mk c.val d.val u.val v.val := rfl

theorem search_val (p : R i) : p.search.val=Outcome.search p.val := rfl
theorem sort_val (p : R i) : p.sort.val=p.val.sort := rfl

theorem W_val (p : R i) : p.W.val=p.val.W := rfl
theorem H_val (p : R i) : p.H.val=p.val.H := rfl
theorem a_val (p : R i) : p.a.val=p.val.a := rfl
theorem b_val (p : R i) : p.b.val=p.val.b := rfl
theorem n_val (p : R i) : p.n.val=p.val.n := rfl
theorem c_val (p : T i) : p.c.val=p.val.c := rfl
theorem d_val (p : T i) : p.d.val=p.val.d := rfl
theorem C_val (p : T i) : p.C.val=p.val.C := rfl

theorem plus_val (x : N i) (y : N j) : (x.plus y).val=x.val+y.val := rfl
theorem minus_val (x : N i) (y : N j) : (x.minus y).val=x.val-y.val := rfl
theorem mul_val (x : N i) (y : N j) : (x.mul y).val=x.val*y.val := rfl
theorem div_val (x : N i) (y : N j) : (x.div y).val=x.val/y.val := rfl
theorem lo_val (x : N i) (y : N j) : (x.lo y).val=min x.val y.val := rfl
theorem hi_val (x : N i) (y : N j) : (x.hi y).val=max x.val y.val := rfl
theorem mod_val (x : N i) (y : N j) : (x.modulo y).val=x.val%y.val := rfl
theorem toInt_val (x : N i) : x.toInt.val=x.val := rfl
theorem unsigned_val (x : Z i) : x.unsigned.val=x.val.toNat := rfl
theorem addZ_val (x : Z i) (y : Z j) : (x.addZ y).val=x.val+y.val := rfl
theorem subZ_val (x : Z i) (y : Z j) : (x.subZ y).val=x.val-y.val := rfl
theorem mulZ_val (x : Z i) (y : Z j) : (x.mulZ y).val=x.val*y.val := rfl
theorem divZ_val (x : Z i) (y : Z j) : (x.divZ y).val=x.val/y.val := rfl
theorem modZ_val (x : Z i) (y : Z j) : (x.modZ y).val=x.val%y.val := rfl

theorem imm_val (n : ℕ) (h : n<32) : (imm n h).val=n := rfl

end Reg

#print axioms Reg.board
#print axioms Reg.sort_val
end PalletLoading.Waste.RAM
