import Mathlib.Data.Finset.Card

/-! Finite Fourier-mode arithmetic for the four-pair Bell phase ansatz. -/

namespace AME86.BellTangent

private def tuples (p : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => (List.range p).flatMap fun x => (tuples p n).map (Int.ofNat x :: ·)

private def zero : List Int := [0, 0, 0, 0]

private def dot (a b : List Int) : Int := (a.zipWith (· * ·) b).sum

private def code (p : Int) (v : List Int) : List (Int × Int) :=
  let x := v[0]!
  let z := v[1]!
  let y := v[2]!
  let w := v[3]!
  [(x,z), (y,w), ((x+y)%p,(z+w)%p),
    ((x-w)%p,(z+y+(if p == 2 then w else 0))%p)]

private def sites : List Nat := List.range 4

private def whole : List (List Int) :=
  sites.map fun i => sites.map fun j => if i == j then 1 else 0

private def basis (p : Nat) (space : List (List Int)) : List (List Int) :=
  (space.foldl (fun (bs, span) u =>
    if span.contains u then (bs, span) else
      (bs ++ [u], span.flatMap fun v => (List.range p).map fun a =>
        v.zipWith (fun x y => (x + a * y) % p) u)) ([], [zero])).1

private def kernel (p site : Nat) : List (List Int) :=
  basis p ((tuples p 4).filter fun u => (code p u)[site]! == (0, 0))

private def cuts : List Nat := (List.range 256).filter fun mask =>
  mask.testBit 0 && ((List.range 8).filter mask.testBit).length == 4

private def binaryWeights : List Int := [1,1,1,1,1,1,0,1,1,0]
private def ternaryWeights : List Int := [0,0,1,0,0,1,0,2,2,2]

private def character (p : Nat) (weights c d : List Int) (mask : Nat)
    (split : List Nat) : Int :=
  let upper := sites.flatMap fun i => (sites.filter (i ≤ ·)).map fun j => (i,j)
  let quadratic := dot weights (upper.map fun (i,j) =>
    c[i]! * d[j]! + (if i == j then 0 else c[j]! * d[i]!))
  let cc := code p c
  let dd := code p d
  quadratic + (split.map fun j =>
    if mask.testBit (2*j) then -dd[j]!.2 * cc[j]!.1 else -dd[j]!.1 * cc[j]!.2).sum

/-- For a nontrivial cut, rows are a basis for the old fibre and columns
are a basis for the displacement space. Each row additionally stores its
linear-character coefficients in the displacement coordinates. -/
private structure CutData where
  fibre : List (List Int)
  directions : List (List Int)
  matrix : List (List Int)

private def data (p : Nat) (weights : List Int) (mask : Nat) : Option CutData :=
  let left := sites.filter fun j => mask.testBit (2*j) && mask.testBit (2*j+1)
  let right := sites.filter fun j => !mask.testBit (2*j) && !mask.testBit (2*j+1)
  if left.length == 2 then none else
  let split := sites.filter fun j => !(left.contains j || right.contains j)
  let fibre := left.head?.elim whole (kernel p)
  let directions := right.head?.elim whole (kernel p)
  some ⟨fibre, directions, fibre.map fun c =>
    directions.map fun d => (character p weights c d mask split) % p⟩

private def frequency (p : Nat) (rows : List (List Int)) (s : List Int) : List Int :=
  rows.map fun r => dot r s % p

private def good (p : Nat) (input : Option CutData) : Bool :=
  input.elim true fun t =>
    ((tuples p t.directions.length).filter fun s =>
      (frequency p t.matrix s).all (· == 0)).length == 1

private def encode (p : Nat) (v : List Int) : Nat :=
  v.foldl (fun a b => a*p + b.toNat) 0

/-- The frequency-to-displacement lookup is built once per cut. -/
private def losses (p : Nat) (modes : List (List Int)) (input : Option CutData) : List Nat :=
  input.elim [] fun t =>
    let freqToShift := (tuples p t.directions.length).foldl (fun table s =>
      let d := whole.map fun unit => dot s (t.directions.map (dot unit)) % p
      table.set! (encode p (frequency p t.matrix s)) d)
      (Array.replicate (p ^ t.fibre.length) zero)
    modes.filterMap fun k =>
      let target := encode p (t.fibre.map fun c => -dot k c % p)
      if dot k freqToShift[target]! % p != 0 then some (encode p k) else none

private def summary (p : Nat) (binary : Bool) : Nat × List Nat :=
  let dataPairs := cuts.map fun c => (data 2 binaryWeights c, data 3 ternaryWeights c)
  let goodPairs := dataPairs.filter fun (a,b) => good 2 a && good 3 b
  let modes := (tuples p 4).drop 1
  let bad := goodPairs.flatMap fun (a,b) => losses p modes (if binary then a else b)
  (goodPairs.length, modes.map fun k => bad.count (encode p k))

theorem binaryLeastLoss :
    (summary 2 true).1 = 28 ∧ ((summary 2 true).2).min? = some 12 := by
  native_decide

theorem ternaryLeastLoss :
    (summary 3 false).1 = 28 ∧ ((summary 3 false).2).min? = some 6 := by
  native_decide

/-- A nonzero product mode can preserve at most 22 of 28 cuts if survival
in that mode requires survival in each factor and each nonzero factor
fails on at least six cuts. -/
theorem productCutBound {C : Type} [DecidableEq C] (cuts left right : Finset C)
    (n : cuts.card = 28)
    (loss : 6 ≤ (cuts \ left).card ∨ 6 ≤ (cuts \ right).card) :
    (cuts ∩ left ∩ right).card ≤ 22 := by
  have h {side : Finset C} (sideLoss : 6 ≤ (cuts \ side).card) :
      (cuts ∩ side).card ≤ 22 := by
    have hn := Finset.card_sdiff_add_card_inter cuts side
    omega
  rcases loss with hleft | hright
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (h hleft)
  · apply le_trans _ (h hright)
    exact Finset.card_le_card fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
        (Finset.mem_inter.mp hx).2⟩

end AME86.BellTangent

#print axioms AME86.BellTangent.binaryLeastLoss
#print axioms AME86.BellTangent.ternaryLeastLoss
#print axioms AME86.BellTangent.productCutBound
