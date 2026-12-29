import PowerMemo

/-!
Construct a candidate table and compressed lines. This elaborator
has no role in the soundness proof. The table entries and all final
coefficient equalities are checked by the kernel.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache

private def constantSheet (s : Sheet) (_ : Nat) := s

private def splitSheet (k : Nat) (left right : Table) (i : Nat) :=
  if i < k then left i else right i

open Lean

private def tree (i : Nat) : Nat → Expr
  | 0 =>
    let s := measureRow binary (source i)
    mkApp (mkConst ``constantSheet) (mkApp3 (mkConst ``Sheet.mk)
      (mkRawNatLit s.grade) (mkRawNatLit s.first) (mkRawNatLit s.second))
  | d+1 =>
    let mid := i + 2^d
    mkApp3 (mkConst ``splitSheet) (mkRawNatLit mid) (tree i d) (tree mid d)

elab "powerSheets%" : term => return tree 0 9

elab "powerLines%" i:num : term => do
  let mut tags : Std.HashMap Nat Nat := {}
  for j in [:128] do
    tags := tags.insert (popular j) j
  let mut bins : Array (List Nat) := Array.replicate 4096 []
  for t in cells 52 id (pairCode i.getNat) do
    let z := t >>> 12
    let key := tags.getD z (128+z)
    bins := bins.modify (t%4096) fun l => key :: l
  let mut lines := []
  for j in [:bins.size] do
    let l := bins[j]!
    unless l.isEmpty do
      let ks ← Meta.mkListLit (mkConst ``Nat) (l.map mkRawNatLit)
      lines := mkApp3 (mkConst ``Line.mk) (toExpr (j%2 == 1))
        (mkRawNatLit (j/2)) ks :: lines
  Meta.mkListLit (mkConst ``Line) lines

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete.Cache
