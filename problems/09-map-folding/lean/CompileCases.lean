import GridSegments
import ProgramEncoding
import Serialized
import SparseNames
import OneHinge

/-!
Small executable cross-checks with the Python compiler. These outputs
are for regression only. No theorem depends on the interpreter.
-/
namespace ThreeRows.Examples
open Transmission Columns Encoding Stamps

def bits {n} (m : MapFolding.Assignment n) : String :=
  String.mk ((Physical.serialize m).toList.map (fun u => if u == 0 then '0' else '1'))

def digits (ns : List Nat) := String.join (ns.map toString)
def csv (ns : List Nat) := String.intercalate "," (ns.map toString)

def dump : IO Unit := do
  for b in [Block.G,.g,.X,.Y,.Z,.A,.a] do
    IO.println (digits b.east ++ "/" ++ digits b.south)
  for seq in [guardWord, jointWord, reverseWindow, variableWord false, variableWord true,
              clauseWord 0, clauseWord 1, clauseWord 2] do
    IO.println (csv seq)

def pair (first : Nat) : Program :=
  ⟨2,1,fun _ => true,fun _ i => if i = first then .x else .y⟩

def profile (f : Program) : String := Id.run do
  let mut word := toString (columns f)
  word := word.push ' '
  for i in [:f.p-1] do
    word := word.push (if f.forward i then '+' else '-')
  for i in [:f.p] do
    word := word.push ' '
    for j in [:f.tests] do
      word := word.push (match f.tile j i with | .x => 'X' | .y => 'Y' | .z => 'Z')
  return word

def pos : Formula 1 1 where
  name := fun _ _ => 0
  positive := fun _ _ => true

def neg : Formula 1 2 where
  name := fun _ _ => 0
  positive := fun j _ => j.val == 0

def mixed : Formula 3 2 where
  name := fun j i => if j.val = 0 then i else ⟨2-i.val,by omega⟩
  positive := fun j i => if j.val = 0 then i.val != 1 else i.val == 1

def largeNames : Source.Input :=
  [⟨#[(2^128+7,true),(0,false),(42,true)],rfl⟩,
   ⟨#[(42,false),(0,true),(2^128+7,false)],rfl⟩]

def dense := Source.rename largeNames

end ThreeRows.Examples

open ThreeRows.Columns ThreeRows.Encoding ThreeRows.Examples

def main : IO Unit := do
  IO.println (bits (assignment (pair 0)))
  IO.println (bits (assignment (pair 1)))
  IO.println (profile (program pos))
  IO.println (profile (program neg))
  IO.println (profile (program mixed))
  dump
  for j in List.finRange 2 do
    IO.println (csv ((List.finRange 3).map fun i => (dense.name j i).val))
