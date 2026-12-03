import Std

namespace AJTBlockTypes

abbrev F := Fin 5
abbrev Key := (Nat × Nat) × (Nat × Nat) × Bool

def ordered (a b : Nat) := (min a b, max a b)
def weight (a b : F) : Nat := (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)

def key (a b c d : F) : Key :=
  (ordered (weight a b) (weight c d),
   ordered (weight a c) (weight b d), a*d != b*c)

/-- Index 0 is the zero row; 1 and 2 are single-coordinate directions.
For nonzero a,b, index 2+b/a runs from 3 to 6. -/
def rowClass (a b : F) : Nat :=
  if a = 0 then (if b = 0 then 0 else 2)
  else if b = 0 then 1
  else 2 + ((b * ([0,1,3,2,4] : List F).getD a.val 0).val)

def pairTag (i j : Nat) : Nat :=
  if i = 0 || j = 0 then
    if i+j = 0 then 0 else if max i j ≤ 2 then 1 else 2
  else if max i j ≤ 2 then
    if i = j then 3 else 4
  else if min i j ≤ 2 then 5
  else if i = j then 6 else 7

/-- Lexicographic key order of the eight inventory equations. -/
def tagKey : Nat → Key
  | 0 => ((0,0),(0,0),false)
  | 1 => ((0,1),(0,1),false)
  | 2 => ((0,2),(1,1),false)
  | 3 => ((1,1),(0,2),false)
  | 4 => ((1,1),(1,1),true)
  | 5 => ((1,2),(1,2),true)
  | 6 => ((2,2),(2,2),false)
  | _ => ((2,2),(2,2),true)

def transposeTag (i : Nat) : Nat := if i = 2 then 3 else if i = 3 then 2 else i

theorem classify : ∀ a b c d : F,
    key a b c d = tagKey (pairTag (rowClass a b) (rowClass c d)) := by decide

theorem classifyTranspose : ∀ a b c d : F,
    key a c b d = tagKey (transposeTag (pairTag (rowClass a b) (rowClass c d))) := by decide

#print axioms classify
#print axioms classifyTranspose
end AJTBlockTypes
