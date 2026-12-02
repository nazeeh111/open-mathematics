import Std

namespace HubPorts

abbrev Edge := Nat × Nat
abbrev Flanks := List (List Nat)
def ports := [0,1,2]
def palette := List.range 6

def meets (x y : Edge) := x.1 == y.1 || x.1 == y.2 || x.2 == y.1 || x.2 == y.2
def core (ends : List Nat) : List Edge :=
  (ports.map fun i => (i,5+ends[i]!)) ++
  (ports.flatMap fun i => [(i,3),(i,4)])

/-- Expanding three times from an edge reaches at least four edges
in any connected component of size at least four. -/
def star (es : List Edge) (cs : List Nat) :=
  let ix := List.range es.length
  (ix.all fun i => ix.all fun j =>
    i == j || cs[i]! != cs[j]! || !(meets es[i]! es[j]!)) &&
  ix.all fun seed => palette.all fun other =>
    let grow := fun reached : List Nat => ix.filter fun j =>
      (cs[j]! == cs[seed]! || cs[j]! == other) &&
      reached.any (fun i => meets es[i]! es[j]!)
    (grow (grow (grow [seed]))).length ≤ 3

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => let ss := subsets xs; ss ++ ss.map (x :: ·)

def choices (ends : List Nat) (i : Nat) :=
  (subsets palette).filter fun f =>
    f.length + ends.count ends[i]! ≤ 3 &&
    ports.all (fun j => ends[j]! != ends[i]! || !f.contains j)

def coherent (ends : List Nat) (f : Flanks) := ports.all fun i => ports.all fun j =>
  (ends[i]! != ends[j]! || f[i]! == f[j]!) &&
  !(f[i]!.contains j && f[j]!.contains i)

def safe (f : Flanks) (w : List Nat) := ports.all fun i => [0,1].all fun h =>
  let t := w[2*i+h]!
  !f[i]!.contains t || (t < 3 && ports.all fun j => w[2*j+h]! != i)

def exceptional (f : Flanks) :=
  f[0]! == f[1]! && f[1]! == f[2]! && f[0]!.length == 2 &&
  ports.all fun i => !f[0]!.contains i

-- Each number encodes the six internal colors, least significant base-six digit first.
def decode (n : Nat) := (List.range 6).map fun k => n / (6^k) % 6
def check (ends codes : List Nat) :=
  let words := codes.map decode
  (words.all fun w => star (core ends) (ports ++ w)) &&
  (choices ends 0).all fun a => (choices ends 1).all fun b => (choices ends 2).all fun c =>
    let f := [a,b,c]
    !(coherent ends f) || exceptional f || words.any (safe f)

theorem ordinaryCases :
    check [0,1,2] [31225,39001,24313,23485,39037,32341,24529,23521,31297,14347,
      13051,11761,28633,44185,29929,14419,13159,11869,14389,13099,11839,39865,
      24565,39937,32305,39721,31909,14353,13063,11767,37741,2546,2504,2288] &&
    check [0,0,1] [45049,30793,29713,7435,6355,5065,7075,5815,4525,2546,
      8746,2504,8529,2288,8523] && check [0,0,0] [45049] := by native_decide

-- In each actual exceptional coloring at least the indicated flank colors
-- are inactive. The two exterior flank colors are always 3 and 4.
def special (stubs w : List Nat) (inactive : Flanks) :=
  star (core ports) (stubs ++ w) &&
  ports.all fun i => [0,1].all fun h =>
    let t := w[2*i+h]!
    !(t == 3 || t == 4) || (inactive[i]!.contains t &&
      ports.all fun j => w[2*j+h]! != stubs[i]!)

theorem exceptionalCases :
    special ports [4,5,2,0,5,1] [[4],[],[]] &&
    special [0,0,0] [1,2,2,4,3,5] [[3,4],[3,4],[3,4]] &&
    special [0,0,1] [1,2,2,3,5,4] [[3,4],[3,4],[3,4]] &&
    special ports [1,3,2,4,0,5] [[3,4],[3,4],[3,4]] := by decide

#print axioms ordinaryCases
#print axioms exceptionalCases
end HubPorts
