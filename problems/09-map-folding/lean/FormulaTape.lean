import BoundedSearch
import SparseNames

/-!
Access to the original sparse input. An equality test compares names
themselves, without interpreting a binary name as a loop bound.
-/
namespace ThreeRows.Bounded
open Source

def raw (s : Input) (j a : Nat) : Nat × Bool :=
  if h : j < s.length ∧ a < 3 then literal s ⟨j,h.1⟩ ⟨a,h.2⟩ else (0,false)

theorem raw_at (s : Input) (j : Fin s.length) (a : Fin 3) :
    raw s j.val a.val = literal s j a := by simp [raw]

def slot (s : Input) (j a : Nat) := (names s).idxOf (raw s j a).1

def formulaTape (s : Input) : Tape
  | 0, _, _, _ => s.length
  | 1, j, a, _ => (raw s j a).2.toNat
  | 2, j, a, k => if (names s)[k]? = some (raw s j a).1 then 1 else 0
  | _+3, _, _, _ => 0

theorem formula_bound (s : Input) : Small (initial (formulaTape s)) (s.length+1) := by
  constructor
  · intro f x y z
    change formulaTape s f x y z ≤ _
    match f with
    | 0 => exact Nat.le_succ _
    | 1 => rw [formulaTape]; cases (raw s x y).2 <;> simp
    | 2 => rw [formulaTape]; split <;> omega
    | _+3 => exact Nat.zero_le _
  · exact fun _ => Nat.zero_le _

structure Data (X : Type) where
  src : X → Input
  reg : X → Nat → Nat

variable {X : Type}

def Data.state (d : Data X) (x : X) : State := ⟨formulaTape (d.src x),d.reg x⟩
def Data.more (d : Data X) : Data (X × Nat) :=
  ⟨fun p => d.src p.1,fun p => ((d.state p.1).push p.2).reg⟩

theorem Data.under_eq (d : Data X) : d.more.state = under d.state := rfl

abbrev Data.l (d : Data X) (x : X) := (d.src x).length
abbrev Data.t (d : Data X) (x : X) := 3*d.l x

theorem Data.ell (d : Data X) : Calc d.state d.l :=
  Calc.read 0 (Calc.k _ 0) (Calc.k _ 0) (Calc.k _ 0)

theorem Data.vars (d : Data X) : Calc d.state d.t := (Calc.k _ 3).mul d.ell

variable {j a k : X → Nat}

theorem Data.sign (d : Data X) (hj : Calc d.state j) (ha : Calc d.state a) :
    Calc d.state (fun x => (raw (d.src x) (j x) (a x)).2.toNat) :=
  Calc.read 1 hj ha (Calc.k _ 0)

theorem Data.equalName (d : Data X) (hj : Calc d.state j) (ha : Calc d.state a)
    (hk : Calc d.state k) :
    Test d.state (fun x => (names (d.src x))[k x]? = some (raw (d.src x) (j x) (a x)).1) := by
  apply ((Calc.read 2 hj ha hk).eq (Calc.k _ 1)).congr
  intro x
  simp [state,formulaTape]

theorem Data.position (d : Data X) (hj : Calc d.state j) (ha : Calc d.state a) :
    Calc d.state (fun x => slot (d.src x) (j x) (a x)) := by
  have check := d.more.more.equalName hj.up.up ha.up.up (Calc.index d.more.state)
  let matchAt (x : X) (i : Nat) :=
    (names (d.src x))[i]? = some (raw (d.src x) (j x) (a x)).1
  have seen := ((Calc.index d.state).add (Calc.k _ 1)).any
    (f := fun (p : X × Nat) i => matchAt p.1 i) check
  have total := d.vars.sum
    (f := fun x i => flag (¬∃ k, k < i+1 ∧ matchAt x k)) seen.not
  apply total.congr
  intro x
  have e := idx_sum (names (d.src x)) (raw (d.src x) (j x) (a x)).1
  rw [size] at e
  exact e

end ThreeRows.Bounded
