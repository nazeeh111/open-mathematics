import BoundaryParser
open Morgan.Boundary Morgan.Indexed

def main : IO Unit := do
  let f ← IO.getStdin
  repeat
    let line ← f.getLine
    if line.isEmpty then break
    let xs := (line.trim.splitOn " ").toArray
    let w := (xs[0]!.toList.map (· == '1')).toArray
    let p := xs[1]!.toNat!
    let a := xs[2]!.toNat!
    let j := xs[3]!.toNat!
    let ev := E.eval w p a j
    IO.println s!"{ev parser.lastPort} {ev parser.count} {ev parser.check} {ev parser.includes}"
