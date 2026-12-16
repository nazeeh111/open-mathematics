import GTZ.Checker
import Lean.Elab.Term

/-!
Fast input for large lists of Farkas multipliers. The elaborator
produces ordinary list constructor terms. It never constructs a proof.
Only `GTZ.Cert.sound` and kernel reduction validate their meaning.
-/
namespace GTZ.Cert

def idx (n : ℕ) : Index := ⟨n % 20, Nat.mod_lt _ (by decide)⟩
def small3 (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩
def small4 (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
def small9 (n : ℕ) : Fin 9 := ⟨n % 9, Nat.mod_lt _ (by decide)⟩

open Lean Elab Term in
private def inputRow (tag : Nat) (a : Int) : TermElabM Expr := do
  let i := a.toNat
  let ix := mkApp (Lean.mkConst ``idx) (mkRawNatLit i)
  let bit := fun k => Lean.mkConst (if i.testBit k then ``Bool.true else ``Bool.false)
  let fixed := fun f => mkApp (Lean.mkConst ``Row.fixed) f
  let single := fun name => mkApp (Lean.mkConst name) ix
  if tag < 13 then
    let names := #[``Facet.qpos, ``Facet.qmax, ``Facet.pmin, ``Facet.pmax, ``Facet.dom,
      ``Facet.domPos, ``Facet.domNeg, ``Facet.orderQ, ``Facet.orderP, ``Facet.weak,
      ``Facet.score, ``Facet.nearA, ``Facet.nearB]
    let arg := if tag == 7 || tag == 8 then mkApp (Lean.mkConst ``small4) (mkRawNatLit i) else ix
    return fixed (mkApp (Lean.mkConst names[tag]!) arg)
  if tag == 14 then return fixed (single ``Facet.reverseScore)
  if tag == 13 then
    let k := i - 1
    let s := if i == 0 then Lean.mkConst ``Shape.a else
      mkApp2 (Lean.mkConst (if i ≤ 9 then ``Shape.brow else if i ≤ 18 then ``Shape.bcol else ``Shape.c))
        (mkApp (Lean.mkConst ``small3) (mkRawNatLit (k/3))) (mkApp (Lean.mkConst ``small3) (mkRawNatLit k))
    return fixed (mkApp (Lean.mkConst ``Facet.away) s)
  if tag == 1000 then return single ``Row.secant
  if tag == 1100 then return single ``Row.lo
  if tag == 1200 then return single ``Row.hi
  if 1300 ≤ tag && tag < 1320 then
    let z := match a with
      | .ofNat v => mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit v)
      | .negSucc v => mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit v)
    return mkApp2 (Lean.mkConst ``Row.tangent) (mkApp (Lean.mkConst ``idx) (mkRawNatLit (tag-1300))) z
  if tag == 2000 then
    -- The cyclic product order in search.cpp is reversed in both
    -- products of row two in GTZ.rules. A lower plane is symmetric.
    -- For an upper plane the two choices exchange on swapping factors.
    let rev := i/8/3 == 1
    let t := if rev && i.testBit 2 then !(i.testBit 1) else i.testBit 1
    let u := if rev && !(i.testBit 2) then !(i.testBit 0) else i.testBit 0
    return mkApp4 (Lean.mkConst ``Row.cof) (mkApp (Lean.mkConst ``small9) (mkRawNatLit (i/8)))
      (bit 2) (Lean.mkConst (if t then ``Bool.true else ``Bool.false))
      (Lean.mkConst (if u then ``Bool.true else ``Bool.false))
  if tag == 3000 then
    return mkApp5 (Lean.mkConst ``Row.det) (mkApp (Lean.mkConst ``small3) (mkRawNatLit (i/16)))
      (bit 3) (bit 0) (bit 1) (bit 2)
  throwError "unknown certificate row"

open Lean Elab Term in
elab "rows% " data:str : term => do
  let args := (data.getString.splitOn " ").toArray
  if args.size % 3 != 0 then throwError "expected triples"
  let t := Lean.mkConst ``Row
  let n := Lean.mkConst ``Nat
  let pair := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) t n
  let cons := mkApp (Lean.mkConst ``List.cons [.zero]) pair
  let prod := mkApp2 (Lean.mkConst ``Prod.mk [.zero,.zero]) t n
  let mut result := mkApp (Lean.mkConst ``List.nil [.zero]) pair
  for j in [:args.size/3] do
    let i := args.size - 3*(j+1)
    let some tag := args[i]!.toNat? | throwError "invalid row identifier"
    let some a := args[i+1]!.toInt? | throwError "invalid row parameter"
    let some w := args[i+2]!.toNat? | throwError "invalid multiplier"
    let r ← inputRow tag a
    result := mkApp2 cons (mkApp2 prod r (mkRawNatLit w)) result
  return result

end GTZ.Cert
