import MajoritySigns

namespace OddSignArchive

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else none

private def hex (s : List Char) : Option Nat :=
  match s with
  | '0' :: 'x' :: c :: cs =>
    (c::cs).foldlM (fun x d => (hexDigit d).map fun k => 16*x+k) 0
  | _ => none

private def split (sep : Char) : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | c::cs, acc =>
    if c == sep then acc.reverse :: split sep cs [] else split sep cs (c::acc)

private def parseLine (line : List Char) : Option (Nat × Nat) := do
  let [seed,s,t,status] := split '\t' line [] | none
  if status.isEmpty || seed.isEmpty || !seed.all (fun c => '0' ≤ c && c ≤ '9') then none
  else return (← hex s, ← hex t)

/-- Parse the four-column search archive. Check the decimal seed, lowercase
hexadecimal masks, a nonempty status and the terminal newline. Row order is retained. -/
def parse (text : String) : Option (List (Nat × Nat)) :=
  match (split '\n' text.toList []).reverse with
  | []::lines => lines.reverse.mapM parseLine
  | _ => none

structure Checked (n : Nat) where
  first : Nat
  second : Nat
  proof : MajoritySigns.Excluded n first second

def pair (c : Checked n) := (c.first,c.second)

/-- The concrete table must parse to exactly the sequence of checked pairs,
including row order and multiplicity. -/
theorem excludes_every_row (n : Nat) (text : String) (checked : List (Checked n))
    (ok : parse text = some (checked.map pair)) (rows : List (Nat × Nat))
    (hs : parse text=some rows) (s t : Nat) (hm : (s,t)∈rows) :
    MajoritySigns.Excluded n s t := by
  rw [ok] at hs
  cases hs
  obtain ⟨⟨a,b,h⟩,_,eq⟩ := List.mem_map.mp hm
  change (a,b) = (s,t) at eq
  cases eq
  exact h

#print axioms excludes_every_row
end OddSignArchive
