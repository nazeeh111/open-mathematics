import GTZ.Frontier

/-!
Print a deterministic shard of the search. Every completed job is flushed
to standard output so work can be resumed from the next index.
-/
open GTZ.Grid

def main (args : List String) : IO UInt32 := do
  let [some depth, some which, some parts, some offset] := args.map String.toNat?
    | do IO.eprintln "Use four natural numbers for depth, shard, shard count and first index."
         return 2
  if parts == 0 || which >= parts || depth > 20 then
    IO.eprintln "Invalid shard or split depth"
    return 2
  let tree := Frontier.plan depth start 121
  let jobs := tree.jobs
  let out ← IO.getStdout
  out.putStrLn s!"prefix {tree.initialNodes} jobs {jobs.length} depth {depth} shard {which} of {parts} offset {offset}"
  out.flush
  for (j,i) in jobs.zipIdx do
    if i % parts == which && offset <= i then
      let n := j.run
      out.putStrLn s!"{i} {n}"
      out.flush
      if n == 0 then
        IO.eprintln s!"Unresolved job {i}"
        return 1
  out.putStrLn "done"
  out.flush
  return 0
