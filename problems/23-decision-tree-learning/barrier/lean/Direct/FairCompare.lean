import Direct.FairNames
import Direct.FairSign
import Direct.FairLex

/-! Glue the integer comparison to the actual cells. The kth copy
uses its own input bits, each replaced by a separate r-bit parity. -/
open UniformBarrier Direct.UniformCost Direct.UniformCost.Width
noncomputable section
namespace Direct.Read
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 8000

def width (j k : ℕ) := k * 4^(j+1)
def radix (j : ℕ) := 2^(4^(j+1))

theorem scale (j k : ℕ) : (radix j)^k = 2^width j k := by
  rw [radix,width,← pow_mul,mul_comm (4^(j+1)) k]

theorem base_pos (j : ℕ) : 0 < radix j := Nat.two_pow_pos _

variable {j k r : ℕ}

def logical (x : Input (Coord j k r)) (i : Fin k) : Input (stage j).Coord :=
  fun a => parity r (fun b => x (i,a,b))

theorem logical_read (i : Fin k) (a : (stage j).Coord) :
    Can (Coord j k r) (fun x => logical x i a) r :=
  (allParities r).reindex (fun b => (i,a,b))

def digits (x : Input (Coord j k r)) := fun i => (level j).symbol (logical x i)
def addr (x : Input (Coord j k r)) := join (radix j) k (digits x)

theorem bounded (x : Input (Coord j k r)) (i) : digits x i < radix j :=
  (level j).width (logical x i)

theorem addr_range (x : Input (Coord j k r)) : addr x < 2^width j k := by
  rw [← scale]
  exact span (base_pos j) (bounded x)

theorem determines (x y : Input (Coord j k r)) (h : addr x = addr y) :
    empty j k r x = empty j k r y := by
  have equal := unique (base_pos j) (bounded x) (bounded y) h
  apply congrArg (parity k)
  funext i
  exact (level j).bit (logical x i) (logical y i) (congrFun equal i)

theorem read_word (i : Fin k) :
    Can (Coord j k r) (fun x => digits x i) (5^(j+1)*r) :=
  (level j).read.pull (fun x => logical x i) (logical_read i)

theorem test_word (i : Fin k) (a : ℕ) :
    Can (Coord j k r) (fun x => decide (digits x i = a)) (4^(j+1)*r) :=
  ((level j).matches a).pull (fun x => logical x i) (logical_read i)

theorem equal (j k r a : ℕ) :
    Can (Coord j k r) (fun x => decide (addr x = a)) (r * width j k) := by
  rw [width, mul_comm r, Nat.mul_assoc]
  exact same_join (digits := digits) (base_pos j) bounded test_word a

theorem compare_with (j k r a : ℕ) :
    Can (Coord j k r) (fun x => decide (a < addr x)) (r * (width j k + 5^(j+1))) := by
  rw [width, mul_comm r,add_mul,Nat.mul_assoc]
  exact lex (digits := digits) (base_pos j) bounded test_word read_word a

end Direct.Read
