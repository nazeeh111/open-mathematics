import ChainProgram
import Lean.Data.Json

open Lean PalletLoading.ChainRuns
structure CRun where
  x : Int
  y : Int
  copies : Nat
  ref : Option Nat
  deriving FromJson

structure CNode where
  w : Nat
  h : Nat
  runs : Array CRun
  swap : Bool
  deriving FromJson

structure Record where
  w : Nat
  h : Nat
  a : Nat
  b : Nat
  n : Nat
  pass : Bool
  count : Option Nat
  depth : Option Nat
  nodes : Array CNode
  deriving FromJson

def CNode.asNode (v : CNode) : Node :=
  ⟨v.w, v.h, v.runs.toList.map (fun r => ⟨(r.x,r.y),r.copies,r.ref⟩), v.swap⟩

def checkRecord (x : Record) (i : Nat) : IO Unit := do
  let p := x.nodes.toList.map CNode.asNode
  let valid := verify x.w x.h x.a x.b x.n p
  unless valid == x.pass do
    throw <| IO.userError s!"case {i}, acceptance {valid} vs {x.pass}"
  if let some c := x.count then
    let d := x.depth.getD 0
    let g := x.a.gcd x.b
    let expected : Entry := ⟨x.w/g,x.h/g,c,d⟩
    let result := read (x.w/g) (x.h/g) (x.a/g) (x.b/g) p
    unless result == some expected do
      throw <| IO.userError s!"case {i}, summary {repr result} vs {repr expected}"
    unless verify x.w x.h x.a x.b x.n p (some d) == x.pass do
      throw <| IO.userError s!"case {i}, depth boundary"
    if verify x.w x.h x.a x.b x.n p (some (d-1)) then
      throw <| IO.userError s!"case {i}, too few levels"

def main : IO Unit := do
  let input ← IO.getStdin
  let mut i := 0
  let mut summaries := 0
  let mut yes := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let obj ← IO.ofExcept (Json.parse line)
    let x ← IO.ofExcept (fromJson? (α := Record) obj)
    checkRecord x i
    i := i+1
    if x.count.isSome then summaries := summaries+1
    if x.pass then yes := yes+1
  IO.println s!"Compared {i} decisions ({yes} accepted), {summaries} full summaries and depth tests."
