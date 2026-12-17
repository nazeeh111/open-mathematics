import Std

/-!
# Finite initial-swap branching table for sixteen couples

Rows are h, g, b, then the twelve successive increments of R at
s = 5,...,16. All units are trillionths. The last checks concern
the analytic bounds on graphs of initial swaps.
-/

namespace IrvingLeather.BranchSixteen
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def table : List (List Nat) :=
  [ [],
    [346574790280, 0, 0, 132121766118, 84383216141, 79990016333, 28280767027, 25937531105, 27773406022, 31578304219, 16110876624, 15898310030, 3396894751, 0, 0],
    [146232797687, 0, 0, 16232786687, 84383216141, 79990016333, 28280767027, 25937531105, 27773406022, 31578304219, 16110876624, 15898310030, 3396894751, 0, 0],
    [92528486154, 54134396945, 0, 0, 23525840324, 25316449758, 28280767027, 25937531105, 27773406022, 31578304219, 16110876624, 15898310030, 3396894751, 0, 0],
    [63684111073, 26772180499, 27067187473, 0, 23525840324, 25316449758, 28280767027, 25937531105, 27659685681, 26798608393, 16110876624, 15898310030, 3396894751, 0, 0],
    [46450843165, 20226644361, 40453277722, 0, 0, 0, 158557939, 25937531105, 27659685681, 26798608393, 16110876624, 15898310030, 3396894751, 0, 0],
    [33736861293, 20226644361, 50566599903, 0, 0, 0, 0, 0, 0, 13587579006, 3396894751, 3396894751, 3396894751, 0, 0],
    [25653494696, 15540172516, 60679922083, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [19952300840, 9838978660, 66106772419, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [16159709521, 6046387341, 65832428898, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [13400763439, 3287441258, 61765494058, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [11175490477, 1639146059, 53785657610, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [9409232317, 1639146059, 44122201091, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8370765352, 600679094, 37991260892, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [7450813629, 11000, 30502570100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [6797789963, 11000, 23051778470, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ]

def D := 10^12
def eps := 94 * 10^9
def reward := 130 * 10^9

def entry (i j : Nat) := (table.getD i []).getD j 0
def h (i : Nat) := entry i 0
def g (i : Nat) := entry i 1
def b (i : Nat) := entry i 2
def p (i : Nat) := h i - g i
def credit (i s : Nat) := (((table.getD i []).drop 3).take (s-4)).sum

def cumulative (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cumulative f i + f (i+1)
def G := cumulative g
def H := cumulative (fun i => (i+1)*h i + b i)
def between (a b : Nat) := (List.range (b+1-a)).map (· + a)


def checkRow (i : Nat) : Bool :=
  h i ≥ h (i+1) && h i ≥ g i && (table.getD i []).length == 15 &&
  (between 3 14).all fun j => entry i j ≥ entry (i+1) j

theorem data :
    table.length = 16 ∧ (between 1 15).all checkRow = true ∧ 0 < h 15 ∧
    (between 3 14).all (fun i => g i ≥ g (i+1)) = true ∧
    g 1 + g 2 + b 1 + b 2 + b 3 = 0 ∧ 10*h 3 ≤ D ∧
    34657*D ≤ 100000*h 1 ∧ 100000*h 1 ≤ 34658*D ∧
    1462*D ≤ 10000*h 2 ∧ 10000*h 2 ≤ 1463*D := by
  decide +kernel

def support (i s : Nat) : Bool :=
  let lhs := 2*((s-max 4 (i+1))*p i + G (i-1))
  let rhs := 2*(b i + credit i s)
  let t := max (G (s-2)) (G (s/2-1) + G ((s+1)/2-1))
  let first := if i == 1 && s ≥ 5 then 2*reward else 0
  let special := if i == 2 then reward else reward - eps
  lhs ≥ rhs + t + first && (if (i == 2 || i == 3) && s ≥ 5 then
    decide (lhs ≥ rhs + 2*special + (2*G (s-3) - G (s-2))) else true)


def supportRow (i : Nat) := (between (max 4 (i+1)) 16).all (support i)
theorem supportTests : (between 1 15).all supportRow = true := by decide +kernel

def scale : Nat := 10^18

/-- Taylor bound of degree eight at one 256th of the argument. -/
def horner (y : Nat) : Nat → Nat
  | 0 => scale
  | j+1 => scale + (y * horner y j) / ((8-j)*scale)

def squareBack (a : Nat) : Nat → Nat
  | 0 => a
  | j+1 => let b := squareBack a j; b*b/scale

def lower (z : Nat) := squareBack (horner (z*scale/(256*D)) 8) 8

def oneLog (x z : Nat) : Bool :=
  let a := lower x
  let c := lower z
  0 < x && 0 < z && scale*(a+c) < a*c

def twoLogs (x y z : Nat) : Bool :=
  let a := lower x
  let d := lower y
  let c := lower z
  scale < a && scale < d && 0 < z && (a-scale)*(d-scale)*c > a*d*scale

def checkDegree (i : Nat) := oneLog (2*h i) (H i + h 2 + if i == 2 then eps else reward)

def singleton (t d : Nat) : Bool :=
  oneLog (h t + 2*h d) (H t + 2*h 1 + h 2 + credit t (d-1) - reward)

def parentPair (a c : Nat) : Bool :=
  let extra := credit (c-1) (a-1) + credit c (a-1)
  twoLogs (2*h a) (h (a-1) + 9*h a / 5 + h c) (H a + H c + h 1 + h 2 + extra)

def row (a : Nat) : Bool :=
  checkDegree a && (between 2 15).all (singleton a) &&
  (between 2 (a-1)).all (parentPair a)

theorem logTests :
    lower (2*h 1) > 2*scale ∧ (between 2 15).all row = true := by decide +kernel

/-- Signed Taylor polynomial at the negative argument, using positive
intermediate values for 0 < u/v < 1 and j from 0 through 19. -/
def reciprocal (u v : Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | j+1 =>
    let (a,d) := reciprocal u v j
    let e := d * v * (19-j)
    (e - a*u, e)


def num := 423789124943
def den := 500000000000

theorem finalTests :
    0 < num ∧ num < den ∧ (cumulative h 15)*den = D*num ∧
    (reciprocal num den 19).2^16 <
      775492 * (reciprocal num den 19).1^16 := by
  decide +kernel

def rlo (t : Nat) := reciprocal t 1000 19

def testT (c d z : Nat) : Bool :=
  let e := lower (d*10^9)
  let (a,b) := rlo z
  (1000+c)*a*e > b*(1000*e+c*scale)

def terminalTest : Bool :=
  let E := lower ((34657 + 14630)*10^7)
  let (a,b) := rlo 160
  let (p,q) := reciprocal (2*34657) 100000 19
  let (x,y) := reciprocal (2*1463) 10000 19
  E > scale && (E-scale)^2*a*q*y > (q-p)*(y-x)*b*E^2

def initial : Bool :=
  let (x,y) := reciprocal (2*1463) 10000 19
  let (j,k) := reciprocal (34658+14630) 100000 19
  let (v,w) := reciprocal (7*1463) 30000 19
  1000*x > 744*y && 100*j > 60*k && 1463*v > 1800*(w-v) &&
  3*744^2*(rlo 200).1 > 1000^2*(rlo 200).2 &&
  744^2*1744 > 1000*982^2 && 600^2*1600 > 1000*750^2 &&
  oneLog (34657*10^7) ((4*34657-13000)*10^7) &&
  oneLog ((2*34657+14620)*10^7) ((3*34657-14630-9400)*10^7)

theorem graph :
    testT 600 200 70 = true ∧ testT 600 400 130 = true ∧
    testT 750 200 80 = true ∧ testT 982 200 94 = true ∧
    terminalTest = true ∧ initial = true := by decide +kernel

#print axioms data
#print axioms supportTests
#print axioms logTests
#print axioms finalTests
#print axioms graph
end IrvingLeather.BranchSixteen
