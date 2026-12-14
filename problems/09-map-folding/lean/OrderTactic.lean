import Lean
import OrderProof

/-!
An untrusted proof builder. Each row is a clause interpreted as a function
from proofs of the reversed inequalities to False. At each unit step the
missing argument becomes a lambda-bound variable. Rules.force turns the
result into the next strict inequality. The kernel checks the resulting
ordinary term, including every reference to the tested order problem.
-/

namespace ThreeRows.Builder
open Lean Meta Elab Tactic

private def reflTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private def num (n : Nat) := mkRawNatLit n
private def lhs (v : Nat) := (v - 1) / 1024
private def rhs (v : Nat) := (v - 1) % 1024
private def flip (v : Nat) := 1024 * rhs v + lhs v + 1

private def ltTy (r : Expr) (v : Nat) :=
  mkApp3 (mkConst ``Less) r (num (lhs v)) (num (rhs v))

private def clauseTy (r : Expr) (c : Array Nat) : Expr :=
  c.foldr (fun v t => mkForall `x .default (ltTy r (flip v)) t) (mkConst ``False)

private def initial (q r m : Expr) (tag : String) (args : List Nat) : Except String Expr :=
  let rule := fun name => mkApp3 (mkConst name) q r m
  match tag, args with
  | "E", [i] => .ok (mkApp2 (rule ``Rules.arrow) (num i) reflTrue)
  | "P", [i] => .ok (mkApp2 (rule ``Rules.given) (num i) reflTrue)
  | "F", [i] => .ok (mkApp2 (rule ``Rules.broken) (num i) reflTrue)
  | "C", [i,j] => .ok (mkApp5 (rule ``Rules.cross) (num i) (num j) reflTrue reflTrue reflTrue)
  | "T", [a,b,c] => .ok (mkApp4 (mkConst ``Rules.cycle) r (num a) (num b) (num c))
  | _, _ => .error "invalid reason"

private abbrev Bindings := Array (Expr × Expr)

private def wrap (bindings : Bindings) (body : Expr) : Expr :=
  bindings.foldr (fun (tp, v) b => mkLet `p tp v b) body

private def derive (q r m : Expr) (db : Array (Array Nat))
    (target : Array Nat) (hints : List Nat) : Except String Expr := do
  -- Values of the dictionary are absolute, one-based binder numbers.
  let mut facts : Std.HashMap Nat Nat := {}
  for x in target, i in [:target.size] do
    facts := facts.insert x (db.size + i + 1)
  let mut binds : Bindings := #[]
  for h in hints do
    if h == 0 || h > db.size then throw "invalid clause index"
    let depth := db.size + target.size + binds.size
    let mut args := #[]
    let mut pivot := 0
    for x in db[h-1]! do
      match facts[x]? with
      | some k => args := args.push k
      | none =>
        if pivot != 0 then throw "non-unit step"
        pivot := x
        args := args.push 0
    if pivot == 0 then
      let term := mkAppN (mkBVar (depth - h)) (args.map fun i => mkBVar (depth - i))
      return target.foldr (fun x b => mkLambda `a .default (ltTy r (flip x)) b) (wrap binds term)
    else
      let term := mkAppN (mkBVar (depth + 1 - h))
        (args.map fun i => mkBVar (if i == 0 then 0 else depth + 1 - i))
      let contra := mkLambda `a .default (ltTy r (flip pivot)) term
      let pf := mkAppN (mkConst ``Rules.force)
        #[q, r, m, num (lhs pivot), num (rhs pivot), reflTrue, contra]
      binds := binds.push (ltTy r pivot, pf)
      facts := facts.insert (flip pivot) (depth + 1)
  throw "no final contradiction"

private def build (q r m : Expr) (data : String) : Except String Expr := do
  let mut db := #[]
  let mut binds : Bindings := #[]
  for line in data.splitOn "\n" do
    if line.isEmpty then continue
    let tag :: rest := line.splitOn " " | throw "missing reason"
    let some numbers := rest.mapM String.toNat? | throw "bad number"
    let raw := numbers.takeWhile (· != 0)
    let clause := raw.toArray
    let args := numbers.drop (clause.size + 1)
    let proof ← if tag == "L" then derive q r m db clause args else initial q r m tag args
    if clause.isEmpty then return wrap binds proof
    binds := binds.push (clauseTy r clause, proof)
    db := db.push clause
  throw "missing empty clause"

elab "order_certificate " h:ident " using " file:str : tactic => withMainContext do
  let m := mkFVar (← getFVarId h)
  let args := (← inferType m).getAppArgs
  let data ← IO.FS.readFile file.getString
  match build args[0]! args[1]! m data with
  | .ok term => closeMainGoal `order_certificate term
  | .error msg => throwError "{msg}"

end ThreeRows.Builder
