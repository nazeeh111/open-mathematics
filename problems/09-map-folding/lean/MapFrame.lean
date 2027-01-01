import Std

/-!
# The two fields of the fixed-height code

The public joint project uses a pair consisting of a unary width
and a list of mountain flags. Each unary bit is tagged. Each list
element is separately delimited. The common pattern is to precede
an actual bit by one and close a field with zero.

The definitions below have no library dependency beyond Std. The
optional file CheckEncoding.lean imports the joint classification
and checks this expansion against its actual encoder by reflexivity.
-/
namespace MapFormats

def delimit (w : List Bool) := w.flatMap (fun b => [true,b]) ++ [false]

def header (n : Nat) := delimit (List.replicate n true)

def payload (a : List Bool) := a.flatMap (fun b => delimit [b])

def frame (n : Nat) (a : List Bool) := header n ++ payload a

def wire (n : Nat) (a : List Bool) := (frame n a).toArray

end MapFormats
