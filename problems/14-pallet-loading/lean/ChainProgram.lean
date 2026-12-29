import ChainRuns
import Mathlib.Data.Int.GCD

/-!
# A verifier for recursive chain records

Input is a child-first list of nodes, with zero-based child indices. Each node
uses the short tile side first unless `swap` is set. The node dimensions are
in normalized units. Positive multiplicities are natural numbers, so the
arithmetic does not require a separate representation of a long run.

Each table entry retains only dimensions, capacity and depth. Neither the
coordinate arrays nor any list indexed by a multiplicity is computed here.
-/
namespace PalletLoading.ChainRuns
open ChainOrder

structure Node where
  w : ℕ
  h : ℕ
  runs : List Run
  swap : Bool := false
  deriving Repr

structure Entry where
  w : ℕ
  h : ℕ
  count : ℕ
  depth : ℕ
  deriving Repr, DecidableEq

/-- Extended Euclid supplies both inverses together. -/
structure Sides where
  a : ℕ
  b : ℕ
  invA : ℤ
  invB : ℤ
  deriving Repr

def sides (a b : ℕ) : Sides :=
  let c := Nat.xgcd a b
  ⟨a, b, c.1, c.2⟩

def Sides.flip (u : Sides) : Sides := ⟨u.b, u.a, u.invB, u.invA⟩

/-- A gap without a child contributes no tiles and has depth zero. An
out-of-bounds index fails the separate `childOK` check. -/
def childValue (table : List Entry) (v : Entry → ℕ) (r : Run) : ℕ :=
  match r.child with
  | none => 0
  | some i => ((table[i]?).map v).getD 0

def childOK (W H x y : ℕ) (table : List Entry) (r : Run) : Bool :=
  match r.child with
  | none => true
  | some i =>
    match table[i]? with
    | none => false
    | some e => decide (e.w = x ∧ e.h = y ∧ x*y < W*H)

def runOK (a b W H f d : ℕ) (table : List Entry) (r : Run) : Bool :=
  let x := width a b f r.move
  let y := height a b d r.move
  decide (0 < r.copies ∧ r.copies ≤ W + H + W*H ∧ x ≤ W ∧ y ≤ H ∧
    0 ≤ ((a : ℤ)*r.move.1 - ↑(f*b)) * (↑(d*a) - (b : ℤ)*r.move.2) ∧
    childValue table Entry.count r * (a*b) ≤ x*y) && childOK W H x y table r

def loss (a b f d : ℕ) (table : List Entry) (rs : List Run) : ℕ :=
  total rs fun r => fee a b f d r.move - childValue table Entry.count r * (a*b)

def nodeDepth (table : List Entry) (rs : List Run) : ℕ :=
  peak (rs.map (childValue table Entry.depth)) + 1

/-- Check both wall expressions, the terms of the loss, the two budgets
and the exact division giving the capacity. -/
def inspect (a b W H f d R T : ℕ) (table : List Entry) (rs : List Run) : Option Entry :=
  let waste := loss a b f d table rs
  if decide (0 < a ∧ 0 < b ∧ f < a ∧ d < b ∧ W = f*b+a*R ∧ H = d*a+b*T) &&
      rs.all (runOK a b W H f d table) && budgetsOK a b R T rs &&
      decide (waste ≤ W*H ∧ (W*H - waste) % (a*b) = 0) then
    some ⟨W, H, (W*H - waste) / (a*b), nodeDepth table rs⟩
  else none

/-- Solve the congruences for the two least nonnegative residues. At
modulus one the residue is zero. The resulting equations are rechecked. -/
def evaluate (u : Sides) (table : List Entry) (v : Node) : Option Entry :=
  let f := ((v.w : ℤ) * u.invB % (u.a : ℤ)).toNat
  let d := ((v.h : ℤ) * u.invA % (u.b : ℤ)).toNat
  inspect u.a u.b v.w v.h f d ((v.w - f*u.b)/u.a) ((v.h - d*u.a)/u.b) table v.runs

/-- Child indices refer to the table as it stood before the current node. -/
def replay (W H : ℕ) (u : Sides) (table : List Entry) : List Node → Option Entry
  | [] => table.getLast?
  | v :: vs =>
    if 0 < v.w ∧ v.w ≤ W ∧ 0 < v.h ∧ v.h ≤ H then
      match evaluate (if v.swap then u.flip else u) table v with
      | none => none
      | some e => replay W H u (table ++ [e]) vs
    else none

def read (W H a b : ℕ) (program : List Node) : Option Entry :=
  replay W H (sides (min a b) (max a b)) [] program

/-- The last node must match the whole normalized input pallet. -/
def accept (W H a b n : ℕ) (program : List Node) (limit : Option ℕ) : Bool :=
  match read W H a b program with
  | none => false
  | some e =>
    decide (e.w = W ∧ e.h = H ∧ n ≤ e.count) &&
      match limit with
      | none => true
      | some k => decide (e.depth ≤ k)

/-- Check a typed certificate on the five original input integers.
A supplied limit bounds chain depth, counting a full grid as one level. -/
def verify (A B u v n : ℕ) (program : List Node) (limit : Option ℕ := none) : Bool :=
  let g := u.gcd v
  decide (0 < A ∧ 0 < B ∧ 0 < u ∧ 0 < v ∧ 0 < n) &&
    accept (A/g) (B/g) (u/g) (v/g) n program limit

end PalletLoading.ChainRuns
