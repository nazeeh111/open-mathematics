import Std

/-!
# A quadrilateral with three five-port attachments

This supplement proves a local transfer statement about abstract path
matchings. Arrange Y, X, Y, X, Y in order. Glue the fifth ports of the
three Y pieces to the first three sides of a central quadrilateral. The
remaining side is the fifth output port. At each of the 11 internal
identifications, both ends must be used or both must be unused.

The 148 witnesses are a sparse positive certificate. Every witness is
replayed directly. The universal statement ranges over all 11 choices at
each Y, with their actual width classes, and all three X choices. The
finite bits are just simultaneous truth values of those 11,979 tests.
-/
namespace ChangingCenters

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev Edge := Nat × Nat
abbrev Card := Nat × Nat

/-- A single bit selects one matching, including the empty matching. -/
def menu : List (Nat × List Edge) := [
  (1, [(0, 1)]),
  (2, [(0, 2)]),
  (4, [(0, 3)]),
  (8, [(0, 4)]),
  (16, [(1, 2)]),
  (32, [(1, 3)]),
  (64, [(1, 4)]),
  (128, [(2, 3)]),
  (256, [(2, 4)]),
  (512, [(3, 4)]),
  (1024, [(0, 1), (2, 3)]),
  (2048, [(0, 2), (1, 3)]),
  (4096, [(0, 3), (1, 2)]),
  (8192, [(0, 1), (2, 4)]),
  (16384, [(0, 2), (1, 4)]),
  (32768, [(0, 4), (1, 2)]),
  (65536, [(0, 1), (3, 4)]),
  (131072, [(0, 3), (1, 4)]),
  (262144, [(0, 4), (1, 3)]),
  (524288, [(0, 2), (3, 4)]),
  (1048576, [(0, 3), (2, 4)]),
  (2097152, [(0, 4), (2, 3)]),
  (4194304, [(1, 2), (3, 4)]),
  (8388608, [(1, 3), (2, 4)]),
  (16777216, [(1, 4), (2, 3)]),
  (33554432, [])]


def leaf : Nat := 75648
def unitY : Nat := 14230654
def twoLeaves : Nat := 14509879
def full : Nat := 14512127
def wideY : Nat := full - 1
def chamber : Nat := 5303  -- 01 02 03 12 13 23 0123 0312

/-- The first coordinate is the width capped at two.
The cards occur in the order L, W, Q, P, p, R, r, S, T, t, V. -/
def ys : List Card :=
  [(0,leaf), (1,unitY), (2,twoLeaves), (2,14512061), (2,14512087),
   (2,14512059), (2,14512103), (2,14511999), (2,14511871),
   (2,14511615), (2,wideY)]

def xs : List Card := [(0,33555585), (1,1078), (2,3255)]

def has (code : Nat) (c : Card) : Bool := (code &&& c.2) == code

structure Choice where
  a : Card
  r : Card
  b : Card
  s : Card
  c : Card

def Listed (q : Choice) : Prop :=
  q.a ∈ ys ∧ q.r ∈ xs ∧ q.b ∈ ys ∧ q.s ∈ xs ∧ q.c ∈ ys

structure Route where
  a : Nat
  r : Nat
  b : Nat
  s : Nat
  c : Nat
  center : Nat

structure Group where
  goal : Nat
  ways : List Route

def enabled (q : Choice) (g : Route) : Bool :=
  has g.a q.a && has g.r q.r && has g.b q.b && has g.s q.s && has g.c q.c

def localEdges (lab : List Nat) (code : Nat) : Option (List Edge) := do
  let (_, pairs) ← menu.find? (fun x => x.1 == code)
  pairs.mapM fun (i,j) => do
    let a ← lab[i]?
    let b ← lab[j]?
    if a == b then failure else return (a,b)

/-- Remove one common side. Two incident ends must concatenate.
An unmatched end or the closing of a component fails. -/
def contract (edges : List Edge) (p : Nat) : Option (List Edge) :=
  let touch := edges.filterMap fun (a,b) =>
    if a == p then some b else if b == p then some a else none
  match touch with
  | [] => some edges
  | [a,b] =>
    if a == b then none
    else some ((a,b) :: edges.filter (fun e => e.1 != p && e.2 != p))
  | _ => none

def sameEdges (target actual : List Edge) : Bool :=
  target.length == actual.length &&
  target.all fun (i,j) => actual.contains (i,j) || actual.contains (j,i)


/-- External names are 0 through 4. Internal names 5 through 12 are
the four joints along the rim. The spokes are 13, 14 and 15. -/
def replay (goal : Nat) (g : Route) : Bool :=
  let result : Option Bool := do
    let a ← localEdges [0,5,2,6,13] g.a
    let r ← localEdges [5,7,6,8] g.r
    let b ← localEdges [7,9,8,10,14] g.b
    let s ← localEdges [9,11,10,12] g.s
    let c ← localEdges [11,1,12,3,15] g.c
    let h ← localEdges [13,14,15,4] g.center
    let path ← [5,6,7,8,9,10,11,12,13,14,15].foldlM contract (a ++ r ++ b ++ s ++ c ++ h)
    let (_, wanted) ← menu.find? (fun x => x.1 == goal)
    return (g.center &&& chamber) == g.center && !wanted.isEmpty && sameEdges wanted path
  result == some true

/-- This statement refers directly to local choices and port contraction.
It does not mention the witness list or the algorithm for finding routes. -/
def Supplies (q : Choice) (p : Nat) : Prop :=
  ∀ i, p.testBit i = true →
    ∃ g goal, replay goal g = true ∧ enabled q g = true ∧ goal.testBit i = true

/-! ## Parallel evaluation of the finite product -/

/-- Concatenate low-order blocks of d bits, first entry first. -/
def pack (d : Nat) : List Nat → Nat
  | [] => 0
  | z :: zs => z % 2^d ||| (pack d zs <<< d)

private theorem packBit {zs : List Nat} {i d j z : Nat}
    (hi : zs[i]? = some z) (hj : j < d) :
    (pack d zs).testBit (i*d + j) = z.testBit j := by
  induction zs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp at hi
      subst b
      simp [pack, Nat.testBit_or, hj, Nat.not_le_of_lt hj]
    | succ i =>
      have h : bs[i]? = some z := by simpa using hi
      have he : (i+1)*d + j = i*d + j + d := by rw [Nat.succ_mul]; omega
      rw [he, pack, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      have hn : ¬ i*d+j+d < d := by omega
      have hy : i*d+j+d ≥ d := by omega
      simpa [hn, hy] using ih h

def repeatBlock (n d value : Nat) : Nat := pack d (List.replicate n value)

private theorem repeatBit {i n d j : Nat} (hi : i < n) (hj : j < d) (m : Nat) :
    (repeatBlock n d m).testBit (i*d+j) = m.testBit j := by
  apply packBit _ hj
  simp [List.getElem?_replicate,hi]

def table (d : Nat) (cards : List Card) (p : Card → Bool) : Nat :=
  pack d (cards.map fun c => if p c then 2^d - 1 else 0)

private theorem tableBit {cards : List Card} {c : Card} {i d j : Nat}
    (hi : cards[i]? = some c) (hj : j < d) (p : Card → Bool) :
    (table d cards p).testBit (i*d+j) = p c := by
  let f := fun c => if p c then 2^d - 1 else 0
  have h : (cards.map f)[i]? = some (f c) := by simp [hi]
  unfold table
  rw [packBit h hj]
  cases hp : p c <;> simp [f, hp, hj]

def colA (p : Card → Bool) := table 1089 ys p
def colR (p : Card → Bool) := repeatBlock 11 1089 (table 363 xs p)
def colB (p : Card → Bool) := repeatBlock 11 1089 (repeatBlock 3 363 (table 33 ys p))
def colS (p : Card → Bool) :=
  repeatBlock 11 1089 (repeatBlock 3 363 (repeatBlock 11 33 (table 11 xs p)))
def colC (p : Card → Bool) :=
  repeatBlock 11 1089 (repeatBlock 3 363 (repeatBlock 11 33 (repeatBlock 3 11 (table 1 ys p))))

structure Reads (q : Choice) (n : Nat) : Prop where
  a : ∀ p, (colA p).testBit n = p q.a
  r : ∀ p, (colR p).testBit n = p q.r
  b : ∀ p, (colB p).testBit n = p q.b
  s : ∀ p, (colS p).testBit n = p q.s
  c : ∀ p, (colC p).testBit n = p q.c

private theorem locate {q : Choice} (ok : Listed q) : ∃ n, Reads q n := by
  rcases ok with ⟨ha,hr,hb,hs,hc⟩
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨u,hu,eu⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨v,hv,ev⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp hc
  have ai : ys[i]? = some q.a := by rw [List.getElem?_eq_getElem hi,ei]
  have au : xs[u]? = some q.r := by rw [List.getElem?_eq_getElem hu,eu]
  have aj : ys[j]? = some q.b := by rw [List.getElem?_eq_getElem hj,ej]
  have av : xs[v]? = some q.s := by rw [List.getElem?_eq_getElem hv,ev]
  have ak : ys[k]? = some q.c := by rw [List.getElem?_eq_getElem hk,ek]
  change i < 11 at hi
  change u < 3 at hu
  change j < 11 at hj
  change v < 3 at hv
  change k < 11 at hk
  have ck : k*1+0 < 11 := by omega
  have cv : v*11+(k*1+0) < 33 := by omega
  have cj : j*33+(v*11+(k*1+0)) < 363 := by omega
  have cu : u*363+(j*33+(v*11+(k*1+0))) < 1089 := by omega
  refine ⟨i*1089+(u*363+(j*33+(v*11+(k*1+0)))), ?_⟩
  constructor <;> intro p
  · exact tableBit ai cu p
  · exact (repeatBit hi cu _).trans (tableBit au cj p)
  · exact (repeatBit hi cu _).trans ((repeatBit hu cj _).trans (tableBit aj cv p))
  · unfold colS
    rw [repeatBit hi cu, repeatBit hu cj, repeatBit hj cv, tableBit av ck]
  · unfold colC
    rw [repeatBit hi cu, repeatBit hu cj, repeatBit hj cv, repeatBit hv ck]
    exact tableBit ak (show 0 < 1 by decide) p

def positive (q : Card) : Bool := q.1 != 0
def notOne (q : Card) : Bool := q.1 != 1
def big (q : Card) : Bool := 2 ≤ q.1
def other (q : Card) : Bool := q.2 != twoLeaves

def active : Nat :=
  (colA positive ||| colR positive ||| colB positive) &&&
  (colB positive ||| colS positive ||| colC positive)

def broad : Nat :=
  active &&& (colA positive ||| colR positive ||| colB big ||| colS positive ||| colC positive)

def common : Nat :=
  broad &&&
  (colA positive ||| colR notOne ||| colB positive ||| colS notOne ||| colC positive) &&&
  (colA positive ||| colR positive ||| colB other ||| colS positive ||| colC positive)

def applies (g : Route) : Nat :=
  colA (has g.a) &&& colR (has g.r) &&& colB (has g.b) &&& colS (has g.s) &&& colC (has g.c)

def reach (ways : List Route) : Nat := ways.foldr (fun g rest => applies g ||| rest) 0

def outputs (area : Nat) (groups : List Group) : Nat :=
  groups.foldr (fun t rest => if (reach t.ways &&& area) == area then t.goal ||| rest else rest) 0

def checked (t : Group) : Bool := t.ways.all (replay t.goal)

def groups : List Group := [
  ⟨1, [
    ⟨65536, 1024, 1024, 1024, 16384, 2⟩,
    ⟨262144, 1024, 1024, 1024, 8192, 2⟩,
    ⟨65536, 1024, 2048, 1024, 8192, 2⟩,
    ⟨65536, 1024, 2, 32, 8192, 2⟩,
    ⟨65536, 2048, 1024, 1024, 8192, 2⟩,
    ⟨8, 32, 1024, 1024, 8192, 2⟩,
    ⟨65536, 1024, 2, 33554432, 64, 2⟩,
    ⟨65536, 1024, 1024, 2, 64, 2⟩,
    ⟨65536, 1024, 1024, 2048, 8192, 2⟩,
    ⟨65536, 2, 32, 1024, 8192, 2⟩,
    ⟨4, 128, 8388608, 1024, 8192, 16⟩,
    ⟨65536, 2, 512, 128, 16, 1⟩,
    ⟨4, 128, 256, 33554432, 64, 16⟩,
    ⟨4, 128, 256, 32, 8192, 16⟩]⟩,
  ⟨2, [
    ⟨1024, 1024, 8192, 4, 256, 16⟩,
    ⟨1024, 1024, 8192, 1, 8, 16⟩,
    ⟨1024, 1024, 1048576, 128, 256, 16⟩,
    ⟨1024, 1024, 1048576, 16, 8, 16⟩,
    ⟨8192, 1, 65536, 1024, 2, 1⟩,
    ⟨1048576, 16, 65536, 1024, 2, 1⟩,
    ⟨8192, 4, 128, 128, 256, 2⟩,
    ⟨8192, 4, 128, 16, 8, 2⟩]⟩,
  ⟨4, [
    ⟨65536, 1024, 1024, 1024, 524288, 2⟩,
    ⟨65536, 1024, 1024, 2, 512, 2⟩,
    ⟨65536, 1024, 524288, 128, 128, 1⟩]⟩,
  ⟨8, [
    ⟨65536, 1024, 1024, 1024, 2, 4⟩,
    ⟨65536, 1024, 8192, 4, 256, 4096⟩,
    ⟨65536, 1024, 524288, 128, 256, 1024⟩,
    ⟨65536, 1024, 8192, 1, 8, 4096⟩]⟩,
  ⟨16, [
    ⟨8388608, 1024, 1024, 1024, 8192, 2⟩,
    ⟨256, 32, 1024, 1024, 8192, 2⟩,
    ⟨128, 128, 8388608, 1024, 8192, 16⟩]⟩,
  ⟨32, [
    ⟨512, 16, 65536, 1024, 1024, 1⟩,
    ⟨64, 1, 65536, 1024, 1024, 1⟩,
    ⟨512, 128, 4194304, 1024, 1024, 1⟩,
    ⟨64, 4, 4194304, 1024, 1024, 1⟩,
    ⟨32, 1024, 8192, 1, 65536, 16⟩,
    ⟨32, 1024, 8192, 4, 4194304, 16⟩,
    ⟨512, 128, 128, 16, 65536, 2⟩,
    ⟨64, 4, 128, 16, 65536, 2⟩]⟩,
  ⟨64, [
    ⟨32, 1024, 1024, 1024, 8192, 128⟩,
    ⟨512, 16, 65536, 1024, 8192, 1024⟩,
    ⟨512, 128, 4194304, 1024, 8192, 1024⟩,
    ⟨64, 1, 65536, 1024, 8192, 1024⟩]⟩,
  ⟨128, [
    ⟨4194304, 1024, 1024, 1024, 524288, 2⟩,
    ⟨128, 16, 65536, 2, 512, 16⟩,
    ⟨4194304, 1024, 524288, 128, 128, 1⟩,
    ⟨128, 128, 4194304, 1024, 524288, 16⟩,
    ⟨4194304, 1024, 1024, 2, 512, 2⟩,
    ⟨128, 16, 65536, 1024, 524288, 16⟩,
    ⟨128, 128, 4194304, 2, 512, 16⟩,
    ⟨256, 32, 1048576, 128, 128, 1⟩,
    ⟨128, 128, 256, 33554432, 512, 16⟩,
    ⟨256, 33554432, 512, 128, 128, 1⟩]⟩,
  ⟨256, [
    ⟨4194304, 1024, 1024, 1024, 2, 4⟩,
    ⟨4194304, 1024, 8192, 4, 256, 4096⟩,
    ⟨256, 32, 1048576, 128, 256, 1024⟩,
    ⟨128, 128, 4194304, 1024, 2, 32⟩,
    ⟨4194304, 1024, 524288, 128, 256, 1024⟩,
    ⟨128, 16, 65536, 1024, 2, 32⟩,
    ⟨128, 128, 16, 4, 256, 128⟩,
    ⟨128, 128, 128, 128, 256, 128⟩,
    ⟨256, 32, 8192, 4, 256, 1024⟩,
    ⟨4194304, 1024, 8192, 1, 8, 4096⟩,
    ⟨256, 33554432, 512, 128, 256, 1024⟩,
    ⟨256, 33554432, 64, 4, 256, 1024⟩,
    ⟨128, 128, 16, 1, 8, 128⟩,
    ⟨256, 32, 8192, 1, 8, 1024⟩]⟩,
  ⟨512, [
    ⟨32, 1024, 1024, 1024, 1048576, 128⟩,
    ⟨512, 16, 65536, 1024, 524288, 4096⟩,
    ⟨512, 128, 4194304, 2, 512, 4096⟩,
    ⟨32, 1024, 1048576, 128, 128, 32⟩,
    ⟨512, 128, 4194304, 1024, 524288, 4096⟩,
    ⟨32, 1024, 8192, 4, 128, 32⟩,
    ⟨512, 16, 4, 128, 128, 4⟩,
    ⟨512, 128, 128, 128, 128, 4⟩,
    ⟨512, 16, 65536, 2, 512, 4096⟩,
    ⟨64, 1, 65536, 1024, 524288, 4096⟩,
    ⟨512, 128, 256, 33554432, 512, 4096⟩,
    ⟨512, 16, 8, 33554432, 512, 4096⟩,
    ⟨64, 1, 65536, 2, 512, 4096⟩,
    ⟨64, 1, 4, 128, 128, 4⟩]⟩,
  ⟨1024, [
    ⟨1024, 1024, 8192, 1, 65536, 16⟩,
    ⟨1024, 1024, 1048576, 16, 65536, 16⟩,
    ⟨1024, 1024, 8192, 4, 4194304, 16⟩,
    ⟨8192, 4, 128, 16, 65536, 2⟩,
    ⟨8192, 1, 65536, 1024, 1024, 1⟩]⟩,
  ⟨2048, [
    ⟨1024, 1024, 524288, 16, 65536, 16⟩,
    ⟨1024, 1024, 8192, 1, 262144, 16⟩,
    ⟨524288, 16, 65536, 1024, 1024, 1⟩,
    ⟨16384, 1, 65536, 1024, 1024, 1⟩,
    ⟨1024, 1024, 16384, 1, 65536, 16⟩,
    ⟨1024, 1024, 8192, 4, 8388608, 16⟩,
    ⟨1024, 1024, 524288, 128, 4194304, 16⟩,
    ⟨1024, 2, 512, 16, 65536, 16⟩,
    ⟨1024, 2, 64, 1, 65536, 16⟩,
    ⟨1024, 2, 512, 128, 4194304, 16⟩,
    ⟨2, 33554432, 512, 16, 65536, 16⟩,
    ⟨2, 33554432, 64, 1, 65536, 16⟩,
    ⟨2, 33554432, 512, 128, 4194304, 16⟩]⟩,
  ⟨8192, [
    ⟨1024, 1024, 1024, 1024, 8192, 128⟩]⟩,
  ⟨16384, [
    ⟨1024, 1024, 1024, 1024, 16384, 128⟩,
    ⟨1024, 1024, 2048, 1024, 8192, 128⟩,
    ⟨2048, 1024, 1024, 1024, 8192, 128⟩,
    ⟨1024, 1024, 2, 32, 8192, 128⟩,
    ⟨2, 32, 1024, 1024, 8192, 128⟩,
    ⟨1024, 1024, 2, 33554432, 64, 128⟩,
    ⟨1024, 1024, 1024, 2, 64, 128⟩,
    ⟨1024, 2048, 1024, 1024, 8192, 128⟩,
    ⟨16384, 1, 65536, 1024, 8192, 1024⟩,
    ⟨1024, 1024, 1024, 2048, 8192, 128⟩,
    ⟨1024, 2, 32, 1024, 8192, 128⟩,
    ⟨8192, 1, 262144, 1024, 8192, 1024⟩,
    ⟨1024, 2, 512, 128, 16, 32⟩,
    ⟨8192, 4, 256, 32, 8192, 1024⟩,
    ⟨2, 33554432, 32, 1024, 8192, 128⟩,
    ⟨2, 33554432, 512, 128, 16, 32⟩,
    ⟨524288, 128, 256, 32, 8192, 4096⟩]⟩,
  ⟨65536, [
    ⟨65536, 1024, 1024, 1024, 1024, 4⟩]⟩,
  ⟨262144, [
    ⟨262144, 1024, 1024, 1024, 1024, 4⟩,
    ⟨65536, 1024, 2048, 1024, 1024, 4⟩,
    ⟨65536, 1024, 1024, 1024, 2048, 4⟩,
    ⟨65536, 1024, 2, 32, 1024, 4⟩,
    ⟨65536, 2048, 1024, 1024, 1024, 4⟩,
    ⟨65536, 1024, 2, 33554432, 32, 4⟩,
    ⟨65536, 1024, 1024, 2, 32, 4⟩,
    ⟨8, 32, 1024, 1024, 1024, 4⟩,
    ⟨65536, 1024, 16384, 1, 65536, 4096⟩,
    ⟨65536, 1024, 1024, 2048, 1024, 4⟩,
    ⟨65536, 1024, 8192, 1, 262144, 4096⟩,
    ⟨65536, 2, 32, 1024, 1024, 4⟩,
    ⟨65536, 2, 512, 16, 65536, 4096⟩,
    ⟨65536, 2, 512, 128, 4194304, 4096⟩,
    ⟨4, 128, 8388608, 1024, 1024, 32⟩,
    ⟨4, 128, 128, 128, 8388608, 128⟩,
    ⟨4, 128, 256, 32, 1024, 32⟩]⟩,
  ⟨524288, [
    ⟨1024, 1024, 1024, 1024, 524288, 128⟩,
    ⟨1024, 1024, 1024, 2, 512, 128⟩,
    ⟨1024, 1024, 524288, 128, 128, 32⟩]⟩,
  ⟨1048576, [
    ⟨1024, 1024, 1024, 1024, 1048576, 128⟩,
    ⟨1024, 1024, 8192, 4, 128, 32⟩,
    ⟨1024, 1024, 1048576, 128, 128, 32⟩]⟩,
  ⟨4194304, [
    ⟨4194304, 1024, 1024, 1024, 1024, 4⟩,
    ⟨128, 16, 65536, 1024, 1024, 32⟩,
    ⟨128, 128, 4194304, 1024, 1024, 32⟩]⟩,
  ⟨8388608, [
    ⟨8388608, 1024, 1024, 1024, 1024, 4⟩,
    ⟨256, 32, 1024, 1024, 1024, 4⟩,
    ⟨128, 128, 8388608, 1024, 1024, 32⟩]⟩]

theorem replayed : groups.all checked = true := by decide +kernel
theorem covered : outputs active groups = unitY ∧
    outputs broad groups = wideY ∧ outputs common groups = full := by decide +kernel

/-! ## From checked rows to arbitrary inputs -/

private theorem findRoute {q : Choice} {n : Nat} (hr : Reads q n)
    (ws : List Route) (h : (reach ws).testBit n = true) :
    ∃ g ∈ ws, enabled q g = true := by
  induction ws with
  | nil => simp [reach] at h
  | cons g tail ih =>
    change (applies g ||| reach tail).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨g,List.mem_cons_self,?_⟩
      simpa only [applies,Nat.testBit_and,hr.a,hr.r,hr.b,hr.s,hr.c,enabled] using h
    · obtain ⟨g',hg',he⟩ := ih h
      exact ⟨g',List.mem_cons_of_mem _ hg',he⟩

theorem sound {q : Choice} {n area : Nat} (hr : Reads q n)
    (inside : area.testBit n = true) (ts : List Group) (ok : ts.all checked = true) :
    Supplies q (outputs area ts) := by
  induction ts with
  | nil =>
    intro i hi
    simp [outputs] at hi
  | cons t tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have rest := ih ok.2
    change Supplies q (if (reach t.ways &&& area) == area then t.goal ||| outputs area tail
      else outputs area tail)
    split
    · rename_i cover
      intro i hi
      rw [Nat.testBit_or,Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · have h := congrArg (fun m : Nat => m.testBit n) (beq_iff_eq.mp cover)
        change (reach t.ways &&& area).testBit n = area.testBit n at h
        rw [Nat.testBit_and,inside,Bool.and_true] at h
        obtain ⟨g,hg,he⟩ := findRoute hr t.ways h
        exact ⟨g,t.goal,List.all_eq_true.mp ok.1 g hg,he,hi⟩
      · exact rest i hi
    · exact rest

def width (q : Choice) := q.a.1 + q.r.1 + q.b.1 + q.s.1 + q.c.1

def firstException (q : Choice) : Prop :=
  q.a.1 = 0 ∧ q.r.1 = 1 ∧ q.b.1 = 0 ∧ q.s.1 = 1 ∧ q.c.1 = 0

def secondException (q : Choice) : Prop :=
  q.a.1 = 0 ∧ q.r.1 = 0 ∧ q.b.2 = twoLeaves ∧ q.s.1 = 0 ∧ q.c.1 = 0

/-- The two internal red positions must both have a nonempty adjacent
contribution. Every admissible input yields the thirteen routes W. At
width at least two it yields the nineteen routes V, and all twenty
outside the two patterns L,1,L,1,L and L,0,Q,0,L. -/
theorem slot {q : Choice} (ok : Listed q)
    (left : 0 < q.a.1 + q.r.1 + q.b.1) (right : 0 < q.b.1 + q.s.1 + q.c.1) :
    Supplies q unitY ∧
    (2 ≤ width q → Supplies q wideY) ∧
    (2 ≤ width q → ¬firstException q → ¬secondException q → Supplies q full) := by
  obtain ⟨n,h⟩ := locate ok
  have ha : active.testBit n = true := by
    simp only [active,Nat.testBit_and,Nat.testBit_or,h.a,h.r,h.b,h.s,h.c,
      positive,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
    omega
  have hb (wide : 2 ≤ width q) : broad.testBit n = true := by
    simp only [broad,Nat.testBit_and,Nat.testBit_or,ha,h.a,h.r,h.b,h.s,h.c,
      positive,big,Bool.true_and,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
    unfold width at wide
    omega
  refine ⟨?_,?_,?_⟩
  · rw [← covered.1]
    exact sound h ha groups replayed
  · intro wide
    rw [← covered.2.1]
    exact sound h (hb wide) groups replayed
  · intro wide ne₁ ne₂
    have hc : common.testBit n = true := by
      simp only [common,Nat.testBit_and,Nat.testBit_or,hb wide,h.a,h.r,h.b,h.s,h.c,
        positive,notOne,other,Bool.true_and,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
      unfold firstException at ne₁
      unfold secondException at ne₂
      omega
    rw [← covered.2.2]
    exact sound h hc groups replayed

def xCard (w : Nat) : Card :=
  (min 2 w, if w == 0 then 33555585 else if w == 1 then 1078 else 3255)

private theorem validX (w : Nat) : xCard w ∈ xs := by
  match w with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | k+2 =>
    change (min 2 (k+2), 3255) ∈ xs
    rw [Nat.min_eq_left (by omega)]
    decide +kernel

/-- Only the table lookup caps widths. This is the ordinary conclusion
of the changing-center slot rule with arbitrary natural input widths. -/
theorem arbitraryWidths {i j k r s a b c : Nat}
    (ha : (min 2 i,a) ∈ ys) (hb : (min 2 j,b) ∈ ys) (hc : (min 2 k,c) ∈ ys)
    (left : 0 < i+r+j) (right : 0 < j+s+k) :
    Supplies ⟨(min 2 i,a), xCard r, (min 2 j,b), xCard s, (min 2 k,c)⟩
      (if i+r+j+s+k = 1 then unitY else wideY) := by
  let q : Choice := ⟨(min 2 i,a), xCard r, (min 2 j,b), xCard s, (min 2 k,c)⟩
  have hq : Listed q := ⟨ha,validX r,hb,validX s,hc⟩
  have l : 0 < q.a.1 + q.r.1 + q.b.1 := by simp only [q,xCard]; omega
  have t : 0 < q.b.1 + q.s.1 + q.c.1 := by simp only [q,xCard]; omega
  have step := slot hq l t
  split
  · exact step.1
  · exact step.2.1 (by simp only [width,q,xCard]; omega)

end ChangingCenters

#print axioms ChangingCenters.replayed
#print axioms ChangingCenters.covered
#print axioms ChangingCenters.sound
#print axioms ChangingCenters.slot
#print axioms ChangingCenters.arbitraryWidths
