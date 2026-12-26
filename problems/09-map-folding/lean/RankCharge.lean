import StripBoundary
import RankDirection

/-! A signed rank calculation for a line of columns. Each ordered
interval contributes only at walls strictly between its own walls. -/
namespace Morgan.Bank
open Comb Arches Sweep

structure Board where
  x : Nat → Nat
  y : Nat → Nat
  s : Strip

def bit (u v : Nat) : Int := if u < v then 1 else 0

def Board.face (b : Board) (i : Nat) := decide (b.x i > b.y i)
def Board.side (b : Board) (i : Nat) : Int := if b.s.dir i = b.face i then 1 else -1
def Board.probe (b : Board) (i k : Nat) := bit (b.x i) (b.x k) - bit (b.y i) (b.x k)
def Board.charges (b : Board) (i k : Nat) := b.side k * b.probe i k
def Board.load (b : Board) (i : Nat) := total (b.charges i) i
def Board.terminal (b : Board) (i : Nat) := if b.s.dir i then (0 : Int) else 1
def Board.ordinate (b : Board) (i : Nat) := b.terminal i + 2*b.load i
def Board.step (b : Board) (i : Nat) := glyph true (b.s.dir i) (b.s.dir (i+1)) (b.s.hit i)

def Board.exterior (b : Board) := ∀ i, 0 < i → i < b.s.n → b.probe i 0 = 0

structure Board.Legal (b : Board) : Prop where
  reverse : ∀ i, i+1 < b.s.n → b.side (i+1) = -b.side i
  localTurn : ∀ i, i+1 < b.s.n → b.terminal (i+1) + 2*b.charges (i+1) i =
    b.terminal i + riseOf (b.step i)
  across : ∀ i k, k+1 < i → i+1 < b.s.n → k%2 = i%2 →
    b.probe i k - b.probe (i+1) k = b.probe i (k+1) - b.probe (i+1) (k+1)

variable {b : Board} {i k : Nat}

theorem balance {f g : Nat → Int} {n : Nat}
    (base : 0 < n → f 0 = g 0)
    (pairs : ∀ i, i+1 < n → i%2 = n%2 → f i + f (i+1) = g i + g (i+1)) :
    total f n = total g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => simp [total,base (by decide)]
    | i+2 =>
      have l := ih i (by omega) (fun _ => base (by omega)) (fun j a e => pairs j (by omega) (by omega))
      have r := pairs i (by omega) (by omega)
      rw [total_step,total_step,total_step,total_step]
      omega

theorem Board.Legal.transfer (e : b.Legal) (g : b.exterior) (hi : i+1 < b.s.n) :
    b.load (i+1) = b.load i + b.charges (i+1) i := by
  unfold Board.load
  rw [total_step]
  apply congrArg (· + b.charges (i+1) i)
  apply balance
  · intro u
    simp [charges,g i u (by omega),g _ (by omega) hi]
  intro k hk eq
  have r := e.across _ _ hk hi eq
  unfold charges
  rw [e.reverse _ (by omega)]
  rw [Int.neg_mul,Int.neg_mul,← Int.sub_eq_add_neg,← Int.sub_eq_add_neg,
    ← Int.mul_sub,← Int.mul_sub]
  congr 1
  omega

theorem Board.Legal.turn (e : b.Legal) (g : b.exterior) (hi : i+1 < b.s.n) :
    b.ordinate (i+1) = b.ordinate i + riseOf (b.step i) := by
  unfold Board.ordinate
  rw [e.transfer g hi]
  have := e.localTurn i hi
  omega

theorem Board.Legal.wind (e : b.Legal) (g : b.exterior) (hi : i < b.s.n) :
    b.ordinate i = b.terminal 0 + total (fun j => riseOf (b.step j)) i := by
  induction i with
  | zero => simp [ordinate,load,total]
  | succ i ih => rw [e.turn g hi,ih (by omega),total_step,Int.add_assoc]

theorem parallel {a c u v : Nat} (h : Apart a c u v)
    (au : a ≠ u) (av : a ≠ v) (cu : c ≠ u) (cv : c ≠ v) :
    bit a u - bit c u = bit a v - bit c v := by
  unfold Apart inside at h
  unfold bit
  split <;> split <;> split <;> split <;> omega

theorem exchange {a b c d u v : Nat}
    (t : Apart a c u v) (s : Apart b d u v)
    (au : a ≠ u) (av : a ≠ v) (cu : c ≠ u) (cv : c ≠ v)
    (bu : b ≠ u) (bv : b ≠ v) (du : d ≠ u) (dv : d ≠ v) :
    (bit a u - bit b u) - (bit c u - bit d u) =
    (bit a v - bit b v) - (bit c v - bit d v) := by
  have l := parallel t au av cu cv
  have r := parallel s bu bv du dv
  omega

end Morgan.Bank
