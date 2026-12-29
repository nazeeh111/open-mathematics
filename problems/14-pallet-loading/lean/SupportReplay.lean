import SupportChecker
import Lean.Data.Json

/-! Runtime comparison with audit_support.py. The stream has one list
of natural numbers per line. The reference values come from direct
enumeration or from a stated closed form on the large inputs. -/

open Lean PalletLoading.Support

private def pair (index : Nat) (W H a b n : Nat) (p q : Probe)
    (expected : Nat) (ends : List Nat) : IO Bool := do
  let yes := verify W H a b n p q
  unless yes == (expected == 1) do
    throw <| IO.userError s!"decision at {index}, expected {expected}, obtained {yes}"
  if !ends.isEmpty then
    let i := p.span W H a b n
    let j := q.span W H a b n
    let got := [i.1,i.2,j.1,j.2]
    unless got == ends do
      throw <| IO.userError s!"endpoints at {index}, expected {ends}, obtained {got}"
  return yes

def main : IO Unit := do
  let input ← IO.getStdin
  let mut walls := 0
  let mut intervals := 0
  let mut pairs := 0
  let mut yes := 0
  let mut ends := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let obj ← IO.ofExcept (Json.parse line)
    let args ← IO.ofExcept (fromJson? (α := List Nat) obj)
    match args with
    | [W,a,b,c,d,expected] =>
      let got := wall W a b c d
      unless got == expected do
        throw <| IO.userError s!"wall {walls}, expected {expected}, obtained {got}"
      walls := walls+1
    | [n,c,d,e,t,i,j] =>
      let got := interval n c d e t
      unless got == (i,j) do
        throw <| IO.userError s!"interval {intervals}, expected {(i,j)}, obtained {got}"
      intervals := intervals+1
    | W::H::a::b::n::u::v::r::s::m::x::y::g::h::z::expected::rest =>
      let result ← pair pairs W H a b n ⟨u,v,r,s,m⟩ ⟨x,y,g,h,z⟩ expected rest
      if result then yes := yes+1
      if !rest.isEmpty then ends := ends+1
      pairs := pairs+1
    | _ => throw <| IO.userError "invalid comparison record"
  IO.println s!"Compared {walls} walls, {intervals} intervals and {pairs} probe pairs."
  IO.println s!"Of these pairs, {yes} proved infeasibility and {ends} had both intervals checked."
