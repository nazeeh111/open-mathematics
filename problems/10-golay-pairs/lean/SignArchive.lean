import Std

namespace SignArchive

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
  let [seed,s,t] := split '\t' line [] | none
  if seed.isEmpty || !seed.all (fun c => '0' ≤ c && c ≤ '9') then none
  else return (← hex s, ← hex t)

/-- Read the public three-column archive, requiring a decimal seed, lowercase
hexadecimal masks, exactly two tabs per row, and the terminal newline. -/
def parse (text : String) : Option (List (Nat × Nat)) :=
  match (split '\n' text.toList []).reverse with
  | []::lines => lines.reverse.mapM parseLine
  | _ => none

/-- Every parsed mask is checked whenever the Boolean archive audit succeeds. -/
theorem mem_checked (archive : Option (List (Nat × Nat))) (count : Nat)
    (checked rows : List (Nat × Nat)) (m : Nat × Nat)
    (audit : (archive.map fun xs => xs.length == count &&
      xs.all fun x => decide (x ∈ checked)) = some true)
    (hr : archive = some rows) (hm : m ∈ rows) : m ∈ checked := by
  rw [hr] at audit
  change some _ = some true at audit
  have h := Bool.and_eq_true _ _ |>.mp (Option.some.inj audit)
  exact of_decide_eq_true (List.all_eq_true.mp h.2 _ hm)

end SignArchive
