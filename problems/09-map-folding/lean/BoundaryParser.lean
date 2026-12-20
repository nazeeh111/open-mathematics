import ChartSyntax

/-! Candidate interval recurrence on a doubled boundary. The only
external data are MV bits. A polynomial clock for this recurrence
does not establish its identification with physical foldability. -/
namespace Morgan.Boundary
open Indexed E Uniform ThreeRows.Bounded.Tableau

-- North and south have codes 0 and 1, convex and reflex 2 and 3.
def cols : E := (len+2)/3
def period : E := 2*cols
def width : E := period+1
def radix : E := 2*width+1
def seam (c : E) := bit (branch (lt (c+1) cols) (2*c+1) (2*c))
def north (c : E) := bit (2*c)
def south (c : E) := bit (2*cols-1+c)
def localOK (c : E) := eq ((north c+south c+seam c+seam (c+1))%2) 1
def shape := lt 0 cols * eq len (3*cols-2)

def rightward (r : E) :=
  branch (lt r cols) (eq (seam r) (seam 0))
    (1-eq (seam (period-1-r)) (seam 0))

def corner (r : E) :=
  let c := branch (lt r cols) r (period-r)
  let isEast := eq (north (c-1)) (seam (c-1))
  let convex := eq isEast (rightward (c-1))
  let inner := eq (lt r cols) convex
  branch (eq r 0 + eq r cols) 3
    (branch (eq (seam (c-1)) (seam c))
      (eq (north (c-1)) (seam (c-1))) (3-inner))

-- Port zero is the root. The following n-1 addresses check
-- odd parity, then come intervals with a signed balance.
def addr (a x y b : E) := cols + (((a*radix+x)*radix+y)*radix+b)
def k := (port-cols)/radix/radix/radix
def i := ((port-cols)/radix/radix)%radix
def j := ((port-cols)/radix)%radix
def s := (port-cols)%radix
def atom (x : E) := branch (lt x 2) 2 (corner ((k+x-1)%period))
def dir (x : E) := branch (lt x 2) (1-x) (rightward ((k+x-2)%period))
def plus := dir i
def top := branch plus i (j-1)
def bot := branch plus (j-1) i
def balance := branch (eq i 1) width s
def mode := alt%7
def splitAt := (alt/7)%radix
def debt := alt/7/radix

structure Move where
  ok : E
  links : E

def noneNeeded (x : E) : Move := ⟨x,0⟩
def one (x a : E) : Move := ⟨x,eq child a⟩
def two (x a b : E) : Move := ⟨x,branch (eq child a) 1 (eq child b)⟩
def choose (x : E) (a b : Move) : Move :=
  ⟨branch x a.ok b.ok,branch x a.links b.links⟩

def leaf := noneNeeded (eq j (i+1) * eq (atom i) 2 * eq balance width)

def skipBottom :=
  let b := atom bot
  let shifted := branch (eq i 0) width (s + 2*b - 1)
  let bounded := branch (eq i 0) (eq s width)
    (lt 0 (s+2*b) * lt shifted radix)
  one (lt b 2 * bounded) (addr k (i+1-plus) (j-plus) shifted)

def matchBoth := one (lt (atom bot) 2 * eq (atom top) (atom bot) * eq balance width)
  (addr k (i+1) (j-1) width)

def freeTop := one (eq i 1 * lt (atom top) 2) (addr k (i+plus) (j-1+plus) width)

def divide :=
  let z := splitAt
  -- On the unbounded lower side, the carried balance at the split
  -- is independent of the requested balance at the near cut.
  let carry := branch (eq i 1) debt s
  two (lt i z * lt (z+1) j * eq (atom z) 3)
    (addr k i z (branch plus carry width))
    (addr k (z+1) j (branch plus width carry))

def joinTop :=
  let z := splitAt
  two (eq (atom top) 3 * eq balance width * lt i z * lt z j)
    (addr k (i+plus) z debt) (addr k z (j-1+plus) (2*width-debt))

def joinBottom :=
  let z := splitAt
  two (eq (atom bot) 3 * lt i z * lt z j)
    (addr k (i+1-plus) z (branch plus balance width))
    (addr k z (j-plus) (branch plus width balance))

def move :=
  choose (eq mode 0) leaf <| choose (eq mode 1) skipBottom <|
  choose (eq mode 2) matchBoth <| choose (eq mode 3) freeTop <|
  choose (eq mode 4) divide <| choose (eq mode 5) joinTop joinBottom

def initialMove : Move :=
  ⟨shape * lt alt period * eq (corner alt) 3 * rightward alt,
    branch (lt 0 child * lt child cols) 1 (eq child (addr alt 0 width width))⟩

def active := lt k period * lt i j * lt j (width+1) * (1-eq (dir i) (dir j))

def rule :=
  choose (eq port 0) initialMove <|
    choose (lt port cols) (noneNeeded (localOK (port-1)))
      ⟨active*move.ok,move.links⟩

def parser : Spec :=
  ⟨addr period 0 0 0,7*radix*radix,rule.ok,rule.links⟩

theorem polynomial : Deterministic (language (system parser)) :=
  decidable_in_P parser

#print axioms polynomial
end Morgan.Boundary
