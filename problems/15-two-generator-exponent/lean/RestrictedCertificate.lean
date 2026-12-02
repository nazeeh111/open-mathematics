import Std

/-!
Standalone native-IO replay of fixed-parity/labels.txt. This is an executable
finite check, NOT a kernel theorem establishing a group-theoretic conclusion.
It rebuilds the affine group, checks the coefficient symmetry, and checks every
edge of every cyclic quotient selected by that symmetry. No generated tables,
Python modules, admitted propositions, or additional axioms are imported.

Compile: lean -c RestrictedCertificate.c RestrictedCertificate.lean
         leanc -O3 -o RestrictedCertificate RestrictedCertificate.c
On newer macOS with the Lean 4.19 bundled linker, add -Wl,-no_data_const
to the leanc command if dyld rejects its DATA_CONST segment.
Run:     ./RestrictedCertificate ../local-test/nonsplit/scaling/fixed-parity/labels.txt

The mathematical bridge from these checks to the class-two character, and from
that character to the group construction, is outside this executable's scope.
-/
namespace RestrictedCertificate

def order : Nat := 15360
def identity : Nat := 65
def fm (x y : Nat) : Nat :=
  let a := (x <<< 1) ^^^ (if x &&& 2 == 0 then 0 else 7)
  (if y &&& 1 == 0 then 0 else x) ^^^ (if y &&& 2 == 0 then 0 else a)
def entry (x i : Nat) : Nat := (x >>> (2*i)) &&& 3
def mm (x y : Nat) : Nat := Id.run do
  let mut z := 0
  for i in [:2] do
    for j in [:2] do
      let v := fm (entry x (2*i)) (entry y j) ^^^
               fm (entry x (2*i+1)) (entry y (2+j))
      z := z ||| (v <<< (4*i+2*j))
  return z
def det (x : Nat) : Nat := fm (entry x 0) (entry x 3) ^^^ fm (entry x 1) (entry x 2)
def encode (v h : Nat) : Nat := 256*v+h
def one : Nat := identity
def generators : Array Nat := #[encode identity identity, 45, 47]
def require (b : Bool) (s : String) : Except String Unit :=
  if b then .ok () else .error s

structure Graph where
  product : Array Nat
  elements : Array Nat
  ids : Array Nat
  steps : Array Nat

@[inline] def Graph.mul (g : Graph) (x y : Nat) : Nat :=
  encode ((x/256) ^^^ g.product[256*(x%256)+y/256]!)
         g.product[256*(x%256)+y%256]!
@[inline] def Graph.idx (g : Graph) (x : Nat) : Nat := g.ids[x]!

def graph : Except String Graph := do
  let mut product := Array.replicate 65536 0
  for a in [:256] do
    for b in [:256] do
      product := product.set! (256*a+b) (mm a b)
  let mut elements := #[one]
  let mut ids := (Array.replicate 65536 order).set! one 0
  let mut steps := #[]
  let shell : Graph := ⟨product, #[], #[], #[]⟩
  for i in [:order] do
    require (i < elements.size) "affine enumeration ended early"
    for gen in generators do
      let next := shell.mul elements[i]! gen
      if ids[next]! == order then
        ids := ids.set! next elements.size
        elements := elements.push next
      steps := steps.push ids[next]!
  require (elements.size == order) "affine group size"
  for x in elements do
    require (det (x%256) == 1) "non-SL linear part"
  return ⟨product, elements, ids, steps⟩

-- Equal-size increasing lists have lexicographic order opposite to the
-- numerical order of their reversed 256-bit membership masks.
def planeMasks (g : Graph) : Except String (Array Nat) := do
  let mut planes : Array Nat := #[]
  for a in [:4] do
    for b in [:4] do
      if a != 0 || b != 0 then
        let v := a ||| (b <<< 4)
        let mut kernel := 0
        let mut image := 0
        for t in [:256] do
          if g.product[256*t+v]! == 0 then
            kernel := kernel ||| (1 <<< (255-t))
          image := image ||| (1 <<< (255-g.product[256*v+t]!))
        for p in #[kernel,image] do
          if !planes.contains p then planes := planes.push p
  planes := (planes.toList.mergeSort (fun a b => a ≥ b)).toArray
  require (planes.size == 10) "ten translation planes"
  for p in planes do
    let mut size := 0
    for t in [:256] do
      if (p >>> (255-t)) &&& 1 == 1 then size := size+1
    require (size == 16) "translation-plane size"
  return planes

structure Labels where
  linear : Array Nat
  pairs : Array Nat -- plane, increasing SL matrix, kind
  aggregated : Array Nat -- square translation, linear matrix, kind
  planes : Array Nat
  hs : Array Nat

def digits (s : String) (bound : Nat) : Except String (Array Nat) := do
  let mut out := #[]
  for c in s.toList do
    require ('0' ≤ c && c ≤ '9') "non-digit in labels"
    let n := c.toNat - '0'.toNat
    require (n < bound) "label out of range"
    out := out.push n
  return out

def load (g : Graph) (text : String) : Except String Labels := do
  let rows := (text.splitOn "\n").filter (fun s => !s.isEmpty)
  let [a,b] := rows | throw "expected exactly two nonempty label lines"
  let linear ← digits a 4
  let pairs ← digits b 2
  require (linear.size == 3*order && pairs.size == 1800) "label lengths"
  let planes ← planeMasks g
  let hs := ((List.range 256).filter (fun h => det h == 1)).toArray
  require (hs.size == 60) "SL matrix count"
  let mut aggregated := Array.replicate (256*256*3) 0
  for j in [:10] do
    for hi in [:60] do
      let h := hs[hi]!
      for k in [:3] do
        let value := pairs[3*(60*j+hi)+k]!
        for t in [:256] do
          if (planes[j]! >>> (255-t)) &&& 1 == 1 then
            let z := 3*(256*t+h)+k
            aggregated := aggregated.set! z (aggregated[z]! ^^^ value)
  return ⟨linear,pairs,aggregated,planes,hs⟩

def cycle (g : Graph) : Except String (Array Nat) := do
  let mut c := #[one]
  for _ in [:4] do c := c.push (g.mul c.back! 47)
  require (g.mul c.back! 47 == one && c.toList.eraseDups.length == 5) "C5 subgroup"
  return c

def symmetry (g : Graph) (l : Labels) : Except String Unit := do
  -- Generator invariance suffices for C5; check original plane coefficients,
  -- not just their aggregate on the order-four transfer.
  for i in [:order] do
    let j := g.idx (g.mul 47 g.elements[i]!)
    for k in [:3] do
      require (l.linear[3*i+k]! == l.linear[3*j+k]!) "linear C5 symmetry"
  for p in [:10] do
    let mut moved := 0
    for t in [:256] do
      if (l.planes[p]! >>> (255-t)) &&& 1 == 1 then
        moved := moved ||| (1 <<< (255-g.product[256*47+t]!))
    let pp := l.planes.toList.idxOf moved
    require (pp < 10) "C5 plane permutation"
    for hi in [:60] do
      let hh := g.product[256*47+l.hs[hi]!]!
      let hhi := l.hs.toList.idxOf hh
      require (hhi < 60) "C5 SL permutation"
      for k in [:3] do
        require (l.pairs[3*(60*p+hi)+k]! == l.pairs[3*(60*pp+hhi)+k]!)
          "pair C5 symmetry"

def canonical (g : Graph) (c : Array Nat) (q : Nat) (long : Bool) : Nat := Id.run do
  let mut best := q
  let qq := if long then g.mul q (g.mul q q) else q
  for i in [:5] do
    let inv := c[(5-i)%5]!
    best := min best (g.mul c[i]! (g.mul q inv))
    best := min best (g.mul c[i]! (g.mul qq inv))
  return best

def representatives (g : Graph) (c : Array Nat) : Except String (Array Nat × Array Nat) := do
  let mut longs := #[]
  let mut shorts := #[]
  let mut nl := 0
  let mut ns := 0
  let mut ng := 0
  for q in g.elements do
    let square := g.mul q q
    if g.mul square square == one then
      if q%256 == identity && det (q/256) != 0 then ng := ng+1
      else if square != one then
        require (square%256 == identity && det (square/256) == 0) "order-four square type"
        nl := nl+1
        if canonical g c q true == q then longs := longs.push q
      else
        ns := ns+1
        if q != one && canonical g c q false == q then shorts := shorts.push q
  require (nl == 3600 && ns == 316 && ng == 180) "full affine case counts"
  require (longs.size == 360 && shorts.size == 63) "canonical C4/C2 orbit counts"
  return (longs,shorts)

def quotient (g : Graph) (l : Labels) (q : Nat) (long : Bool) : Except String Unit := do
  let m := if long then 4 else 2
  let square := g.mul q q
  let mut packet := Array.replicate order order
  let mut norm := Array.replicate (3*order) 0
  let mut nr := 0
  for i in [:order] do
    if packet[i]! == order then
      nr := nr+1
      let mut orbit := #[i]
      for _ in [:m-1] do
        orbit := orbit.push (g.idx (g.mul q g.elements[orbit.back!]!))
      require (g.idx (g.mul q g.elements[orbit.back!]!) == i) "cyclic orbit closure"
      require (orbit.toList.eraseDups.length == m) "cyclic orbit length"
      for j in orbit do packet := packet.set! j i
      for k in [:3] do
        let mut value := 0
        for j in orbit do value := value+l.linear[3*j+k]!
        if long then
          let h := g.elements[i]!%256
          let sh := g.elements[orbit[1]!]!%256
          value := value+2*(l.aggregated[3*(256*(square/256)+h)+k]! +
                            l.aggregated[3*(256*(square/256)+sh)+k]!)
        else value := 2*value
        norm := norm.set! (3*i+k) (value%4)
  require (nr*m == order && packet[0]! == 0) "quotient orbit partition"
  let mut labels := (Array.replicate order 4).set! 0 0
  let mut queue := #[0]
  for cursor in [:nr] do
    require (cursor < queue.size) "quotient graph disconnected"
    let i := queue[cursor]!
    for k in [:3] do
      let dest := packet[g.steps[3*i+k]!]!
      let cost := (norm[3*i+k]! + 4 - (if k == 0 then 0 else norm[3*dest+k]!))%4
      let value := (labels[i]!+cost)%4
      if labels[dest]! == 4 then
        labels := labels.set! dest value
        queue := queue.push dest
      else require (labels[dest]! == value) s!"nonzero quotient loop: q={q}, vertex={i}, kind={k}"
  require (queue.size == nr) "quotient vertex coverage"

def run (text : String) : IO Unit := do
  let get {α : Type} (x : Except String α) : IO α :=
    match x with
    | .ok a => pure a
    | .error e => throw (IO.userError e)
  let g ← get graph
  let l ← get (load g text)
  let c ← get (cycle g)
  get (symmetry g l)
  let (longs,shorts) ← get (representatives g c)
  IO.println "Affine enumeration and original-label C5 symmetry verified."
  for i in [:longs.size] do
    get (quotient g l longs[i]! true)
    if (i+1)%30 == 0 then IO.println s!"C4 quotient loop checks: {i+1}/360"
  for q in shorts do get (quotient g l q false)
  -- Identity-image fourth-power chains are four times integral cycles, so
  -- their linear values and binary quadratic terms vanish automatically.
  let x := g.steps[0]!
  get (require (g.steps[3*x]! == 0) "target square downstairs")
  let target := 2*(l.linear[0]!+l.linear[3*x]!)%4
  get (require (target == 2) "target must evaluate to two")
  IO.println "PASS: all quotient edges in 360 C4 and 63 C2 representatives."
  IO.println "Full case enumeration: 3600 order-four, 315 nonidentity bad involutions, identity; 180 good images."
  IO.println "Target x^8 evaluates to 2 modulo four."
  IO.println "Scope: native IO certificate checker; not a kernel theorem or a formal proof of the group-theoretic bridge."

end RestrictedCertificate

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: RestrictedCertificate labels.txt")
  RestrictedCertificate.run (← IO.FS.readFile path)
