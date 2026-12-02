import OrderCNF

def main (args : List String) : IO UInt32 := do
  let width :: bits :: rest := args
    | IO.eprintln "Usage: CheckOrderCNF WIDTH BITS [PROOF.lrat]"; return 2
  let some n := width.toNat? | IO.eprintln "Expected a natural width"; return 2
  if n == 0 then
    IO.eprintln "Width must be at least 1"
    return 2
  let labels := bits.toList.toArray
  if labels.size != 2 * n + 3 * (n - 1) || !labels.all (fun c => c == '0' || c == '1') then
    IO.eprintln "Expected exactly 2*n + 3*(n-1) physical labels, each 0 or 1"
    return 2
  let mv := MapFolding.OrderCNF.physicalAssignment n labels
  match rest with
  | [] =>
    IO.print (MapFolding.OrderCNF.generate mv).dimacs
    return 0
  | [path] =>
    match MapFolding.OrderCNF.verify mv (← IO.FS.readBinFile path) with
    | .ok () =>
      IO.println "LRAT verified UNSAT for the generated stack formula"
      return 0
    | .error message => IO.eprintln message; return 1
  | _ => IO.eprintln "Usage: CheckOrderCNF WIDTH BITS [PROOF.lrat]"; return 2
