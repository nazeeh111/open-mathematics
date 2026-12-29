import PCNumbers
import PCTests

/-!
The upper certificate consists of triangular overlaps and three families
of necessary fourth powers in the original marked group. All indices
in a parsed query are genuine table indices. An invalid overlap or
unjustified orbit template is rejected.
-/

namespace UniversalInvolutionGroup.PC.Certificate

abbrev size := 7754

inductive Query
  | triangle (i j k : Ix)
  | simple (x a y b : Ix)
  | bracket (x a y b z c : Ix)
  | orbit (z j k y b : Ix)

def field (v k : Nat) : Ix :=
  ⟨((v >>> (2 + 9*k)) % 512) % 268, Nat.mod_lt _ (by decide)⟩

def query (r : Nat) : Query :=
  let v := source r
  let t := v % 4
  let u := field v
  if t = 0 then .triangle (u 0) (u 1) (u 2)
  else if t = 1 then .simple (u 0) (u 1) (u 2) (u 3)
  else if t = 2 then .bracket (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
  else .orbit (u 0) (u 1) (u 2) (u 3) (u 4)

/-- A representative of the conjugate of letter x by letter a,
up to a central factor in the upper calculations. -/
def short (x a : Ix) :=
  if x = a then 2^x.val
  else 2^x.val ^^^ correction (max x.val a.val) (min x.val a.val)

def squareTwice (l : List Nat) : Option Nat :=
  match run delta (l++l) with
  | none => none
  | some (x,_) =>
    match run delta [x,x] with
    | none => none
    | some (y,e) => if y = 0 then some e else none

def allowed (j k : Ix) :=
  4 ≤ j.val ∧ (k.val = leftParent j.val ∨ k.val = rightParent j.val)

instance (j k : Ix) : Decidable (allowed j k) := by unfold allowed; infer_instance

def answer : Query → Option Nat
  | .triangle i j k =>
    if i ≤ j ∧ j ≤ k ∧ i < k then overlap delta i.val j.val k.val else none
  | .simple x a y b => squareTwice [short x a,short y b]
  | .bracket x a y b z c =>
    let p := short x a
    let q := short y b
    squareTwice [p,q,p,q,short z c]
  | .orbit z j k y b =>
    if allowed j k then squareTwice [2^z.val,short z k,short z j,short y b]
    else none

def present (i j k : Nat) : Bool :=
  let r := address i j k
  decide (r < size) && match query r with
    | .triangle a b c => i == a.val && j == b.val && k == c.val
    | _ => false

def covered (i j k : Nat) : Bool :=
  i == k || present i j k || (overlap delta i j k).isSome

def coverAt (k : Nat) : Bool :=
  allBelow (fun j =>
    allBelow (fun i => covered i j k) (min (j+1) (start (11-weight j-weight k)))) (k+1)

def rangeTest (p : Nat → Bool) (lo hi : Nat) : Bool :=
  allBelow (fun i => p (lo+i)) (hi-lo)

def PassRange (p : Nat → Bool) (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → p i = true

theorem of_rangeTest {p lo hi} (check : rangeTest p lo hi = true) : PassRange p lo hi := by
  intro i a b
  have h := allBelow_spec check (show i-lo < hi-lo by omega)
  rwa [Nat.add_sub_of_le a] at h

theorem PassRange.join {p lo mid hi} (l : PassRange p lo mid) (r : PassRange p mid hi) :
    PassRange p lo hi := by
  intro i a b
  by_cases h : i < mid
  · exact l i a h
  · exact r i (by omega) b

end UniversalInvolutionGroup.PC.Certificate
