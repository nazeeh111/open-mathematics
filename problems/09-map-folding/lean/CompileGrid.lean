import BitParser

/-! One formula per line. With no options, read decimal names with
optional minus signs in groups of three. A blank line denotes the
empty formula. With bits, read the binary language of BitParser.
The empty string is then malformed. Its output, like that of every
malformed bit string, is the fixed negative six-column grid. -/
namespace ThreeRows.CLI

def token (s : String) : Option (Nat × Bool) := do
  let neg := s.startsWith "-"
  let name ← (if neg then s.drop 1 else s).toNat?
  return (name,!neg)

def triples : List (Nat × Bool) → Option Source.Input
  | [] => some []
  | a::b::c::rest => do return ⟨#[a,b,c],rfl⟩ :: (← triples rest)
  | _ => none

def parse (s : String) : Option Source.Input := do
  let items := (s.trim.splitOn " ").filter (fun x => !x.isEmpty)
  triples (← items.mapM token)

def bit : Char → Option Bool
  | '0' => some false
  | '1' => some true
  | _ => none

def translate (binary : Bool) (s : String) : Option (Array Nat) := do
  if binary then
    let bits ← s.trim.toList.mapM bit
    return Bounded.Bits.compileWord bits.toArray
  return Tabulated.compile (← parse s)

def render (v : Array Nat) : String :=
  String.mk (v.toList.map (fun x => if x == 0 then '0' else '1'))

end ThreeRows.CLI

def main (args : List String) : IO UInt32 := do
  let binary := args == ["bits"]
  if !args.isEmpty && !binary then
    IO.eprintln "usage: CompileGrid.lean [bits]"
    return 1
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some v := ThreeRows.CLI.translate binary line | do
      IO.eprintln (if binary then "expected a binary word"
        else "expected space-separated triples of signed decimal names")
      return 1
    IO.println (ThreeRows.CLI.render v)
    (← IO.getStdout).flush
  return 0
