import Lean.Elab.Term
import PCData

/-!
Untrusted construction of test inputs. Each output term is a balanced
tree containing only natural number literals and the two functions
`leaf` and `split`. Coverage is proved separately by kernel reduction.
The elaborator neither constructs a proof nor passes an answer to an axiom.
-/

namespace UniversalInvolutionGroup.PC.Power.Sample

def leaf (v : Nat) (_ : Nat) : Nat := v
def split (m : Nat) (l r : Nat → Nat) (i : Nat) : Nat := if i < m then l i else r i

structure Block where
  width : Nat
  columns : Array Nat
  deriving Inhabited

private def includeBit (off on_ : Block) : Block := Id.run do
  if on_.width = 0 then return ⟨off.width, off.columns.push 0⟩
  let mut v := Array.mkEmpty (off.columns.size + 1)
  for j in [:off.columns.size] do
    v := v.push (off.columns[j]! ||| (on_.columns[j]! <<< off.width))
  return ⟨off.width + on_.width, v.push (((1 <<< on_.width) - 1) <<< off.width)⟩

private def includeMark (off on_ : Block) : Block := Id.run do
  if on_.width = 0 then return ⟨off.width, off.columns ++ #[0,0,0,0]⟩
  let mut v := Array.mkEmpty (off.columns.size + 4)
  for j in [:off.columns.size] do
    let b := on_.columns[j]!
    let pair := b ||| (b <<< on_.width)
    let four := pair ||| (pair <<< (on_.width*2))
    v := v.push (off.columns[j]! ||| (four <<< off.width))
  for j in [:4] do
    v := v.push (((1 <<< on_.width) - 1) <<< (off.width + j * on_.width))
  return ⟨off.width + on_.width*4, v⟩

def generate (sides degree : Nat) (sparse : Bool) : Block := Id.run do
  let mut rows : Array Block := Array.replicate (degree+1) ⟨1,#[]⟩
  for _ in [:sides] do
    for k in [:268] do
      let j := 267-k
      if sparse && j < 3 then continue
      let mut next := Array.mkEmpty (degree+1)
      let c := weight j
      for d in [:degree+1] do
        let r := if c ≤ d then rows[d-c]! else default
        let l := rows[d]!
        next := next.push (if sparse && j == 3 then includeMark l r else includeBit l r)
      rows := next
  let ans := rows[degree]!
  return { ans with columns := ans.columns.reverse }

open Lean

private def tree (v : Array Nat) (lo hi : Nat) : Nat → Expr
  | 0 => mkApp (mkConst ``leaf) (mkRawNatLit v[lo]!)
  | depth+1 =>
    if lo+1 < hi then
      let mid := (lo+hi)/2
      mkApp3 (mkConst ``split) (mkRawNatLit mid) (tree v lo mid depth) (tree v mid hi depth)
    else mkApp (mkConst ``leaf) (mkRawNatLit v[lo]!)

elab "sampleColumns%" sides:num "," degree:num "," sparse:num : term => do
  let b := generate sides.getNat degree.getNat (sparse.getNat != 0)
  return tree b.columns 0 b.columns.size 12

end UniversalInvolutionGroup.PC.Power.Sample
