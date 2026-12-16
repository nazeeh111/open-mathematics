import Std

/-!
# A finite rational calculation for the singleton estimate

All endpoints and charges are evaluated as fractions of natural numbers.
We keep positive denominators and round each contribution *up* at the
last step. No floating-point evaluation or external numerical data are used.
-/
namespace IrvingLeather.Mesh

set_option maxRecDepth 16000
set_option maxHeartbeats 0

structure Frac where
  top : Nat
  bot : Nat

def rat (a : Nat) (b : Nat := 1) : Frac := ⟨a,b⟩
def add (a b : Frac) : Frac := ⟨a.top*b.bot+b.top*a.bot,a.bot*b.bot⟩
def diff (a b : Frac) : Frac := ⟨a.top*b.bot-b.top*a.bot,a.bot*b.bot⟩
def mul (a b : Frac) : Frac := ⟨a.top*b.top,a.bot*b.bot⟩
def le (a b : Frac) : Bool :=
  0 < a.bot && 0 < b.bot && a.top*b.bot ≤ b.top*a.bot
def high (a b : Frac) : Frac := if le a b then b else a
def sq (a : Frac) := mul a a
def one := rat 1
def mesh (j : Nat) := rat (96*j) (48^2 + j^2)
def reserve (j : Nat) := high (rat 7 6) (add one (sq (rat j 48)))
def idle (j : Nat) := high (reserve j)
  (add one (mul (rat 1 4) (mul (mesh j) (sq (reserve j)))))
def k (j : Nat) := mul (rat 1 5) (sq (idle j))
def u (j : Nat) := mul (mesh j) (reserve j)

/-- Local decision inequalities, including the allowed live-factor ranges. -/
def localCheck (j : Nat) : Bool :=
  let t := mesh j
  let D := reserve j
  let V := idle j
  let cost := high (high (mul t (u j)) (mul (rat 1 2) (u j))) (k j)
  let raw := high (u j) (k j)
  le (mesh (j-1)) t && le t one && le (rat 7 6) D && le D V && le V (rat 2) &&
  le (add (rat D.bot D.top) (mul (rat 1 4) cost)) one &&
  le (add one (mul (rat 1 4) (mul D raw))) V

def js := (List.range 48).map (· + 1)

theorem decision : js.all localCheck = true ∧
    (mesh 0).top = 0 ∧ (mesh 48).top = (mesh 48).bot := by
  decide +kernel

def charge (j : Nat) (i : Nat) : Frac :=
  let a := u j
  let D := reserve j
  match i with
  | 0 => mul (rat 1 2) (mul (sq a) D)
  | 1 => mul D (k j)
  | 2 => mul (rat 1 4) (sq (sq a))
  | _ => mul (rat 1 2) (mul (mul a (k j)) (high one a))

def piece (i j : Nat) : Frac :=
  mul (diff (mesh j) (mesh (j-1))) (charge j i)

def up (r : Frac) : Nat := (1000000*r.top+r.bot-1)/r.bot

theorem upward (r : Frac) (h : 0 < r.bot) : 1000000*r.top ≤ up r * r.bot := by
  have hlt := Nat.lt_mul_div_succ (1000000*r.top+r.bot-1) h
  unfold up
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r.bot] at hlt
  omega

def totalCheck (j : Nat × Nat) : Bool :=
  let xs := js.map (piece j.1)
  xs.all (fun r => 0 < r.bot) &&
  (xs.map up).sum < j.2*1000 && j.2*800 < 343*1000

/-- Right sums, with each upper bound in thousandths. -/
theorem bounds : [(0,421),(1,400),(2,218),(3,144)].all totalCheck = true := by
  decide +kernel

#print axioms decision
#print axioms upward
#print axioms bounds
end IrvingLeather.Mesh
