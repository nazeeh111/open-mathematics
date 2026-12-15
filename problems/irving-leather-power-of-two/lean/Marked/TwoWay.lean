import Std

/-!
# Arithmetic for the two-direction estimate

The 28 rows give h, g, b and r in trillionths, followed by k in units.
A common denominator clears the divisions in the formulas through
degree 110. All checks use natural numbers and kernel reduction.

The analytic estimates and their relation to these tests, in particular
the signs of the Taylor remainders, are proved in the paper.
-/
namespace IrvingLeather.TwoWay

set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table : List (Nat × Nat × Nat × Nat × Nat) :=
  [ (0, 0, 0, 0, 0),
    (346574590280, 0, 0, 25910835633, 4),
    (155952573429, 0, 0, 20063706185, 4),
    (99297037324, 65468762238, 0, 13934252806, 5),
    (66698988949, 41975820493, 32734375119, 13934252806, 7),
    (46809918302, 28680713552, 53722285365, 8675175532, 9),
    (34029215476, 19254755423, 68062642142, 5367938936, 11),
    (25488757080, 11148400304, 76616176527, 4712979065, 12),
    (19841436456, 7880029571, 66287370380, 3079635574, 14),
    (15913879030, 6286501319, 57537934720, 3079635574, 16),
    (13121547410, 6286501319, 45820063468, 2417991932, 18),
    (10995071293, 5420871141, 42749826817, 2417991932, 20),
    (9359986129, 5419971344, 37693941707, 1621254632, 21),
    (8125905263, 4521721304, 37830574958, 1621254632, 23),
    (7070431116, 3927180456, 37365312406, 1165646723, 25),
    (6198013506, 3054762846, 38149242203, 1148578124, 27),
    (5518382741, 2807947170, 35896678945, 1001086860, 28),
    (4959064461, 2249078789, 35991491152, 949588773, 30),
    (4473017335, 2180259953, 32609986239, 862360958, 32),
    (4046183822, 1951770284, 30974531517, 842600921, 34),
    (3670941854, 1771634373, 29337580368, 782367670, 36),
    (3343450399, 1771634373, 26589975626, 782367670, 37),
    (3051333389, 1584003544, 25938287544, 746750849, 39),
    (2809669930, 1405696345, 25548111167, 689028271, 41),
    (2591272104, 1320656325, 24349613675, 649050572, 43),
    (2394708121, 1255909050, 23345120554, 615934018, 44),
    (2216128177, 1125998200, 23052728039, 615934018, 46),
    (2054569514, 1040694447, 22326047169, 563147975, 48),
    (1916003568, 940118425, 22010957222, 525158050, 50) ]

def factor := 4000 * 8459186303771933270031071135011330564571916235200
def D := factor * 10^12
def C := factor * 1463942107496

def entry (i : Nat) := table.getD i (0,0,0,0,50)
def h (i : Nat) : Nat :=
  if i ≤ 28 then factor * (entry i).1 else C / (i * (i-1))
def g (i : Nat) : Nat :=
  if i ≤ 28 then factor * (entry i).2.1 else h i / 2
def b (i : Nat) : Nat :=
  if i ≤ 28 then factor * (entry i).2.2.1 else (414*i-230)*h i/1000
def r (i : Nat) : Nat := factor * (entry i).2.2.2.1
def k (i : Nat) : Nat := (entry i).2.2.2.2
def p (i : Nat) := h i - g i
def credit (i s : Nat) := r i * (s-k i)

def cumulative (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cumulative f i + f (i+1)
def G := cumulative g
def H := cumulative (fun i => (i+1)*h i + b i)
def between (a b : Nat) := (List.range (b+1-a)).map (· + a)

def checkTail (i : Nat) : Bool :=
  h i * (i*(i-1)) == C && h i == 2*g i && 1000*b i == (414*i-230)*h i &&
  r i == 0 && k i == 50

def checkRow (i : Nat) : Bool :=
  h i ≥ h (i+1) && h i ≥ g i && r i ≥ r (i+1) && k i ≤ k (i+1) &&
  2*p i ≥ 2*r i + g 29

theorem data :
    0 < factor ∧ table.length = 29 ∧ (between 29 110).all checkTail = true ∧
    (between 1 28).all checkRow = true ∧ 0 < h 29 ∧
    (between 3 28).all (fun i => g i ≥ g (i+1)) = true ∧ 4 ≤ k 1 ∧
    g 1 + g 2 + b 1 + b 2 + b 3 = 0 ∧ 10*h 3 ≤ D ∧
    g 28 ≥ h 57 ∧ 56*G 28 ≥ 112*b 29 + C ∧
    414*28 > 460 ∧ 1414^2 < 2*1000^2 ∧ 1414*1460 > 2*1000^2 ∧
    (1414*28-730)^2 ≤ 2*28*27*1000^2 ∧
    1414*C ≥ 2070*D ∧ 77*C*28 ≥ (200+7*30)*D ∧ 77*C > 7*D := by
  decide +kernel

def support (i s : Nat) : Bool :=
  let lhs := 2*((s-max 4 (i+1))*p i + G (i-1))
  let t := max (G (s-2)) (G (s/2-1) + G ((s+1)/2-1))
  lhs ≥ 2*(b i + credit i s) + t

def balancedTail (i j : Nat) : Bool :=
  b i + (i+1)*p i + G (j-1) ≤ 2*j*p i + G (i-1)

def supportRow (i : Nat) := (between (max 4 (i+1)) 58).all (support i)
def tailRow (i : Nat) := (between 3 28).all (balancedTail i)

private theorem supportTests_1_7 : (between 1 7).all supportRow = true := by
  decide +kernel

private theorem supportTests_8_14 : (between 8 14).all supportRow = true := by
  decide +kernel

private theorem supportTests_15_21 : (between 15 21).all supportRow = true := by
  decide +kernel

private theorem supportTests_22_28 : (between 22 28).all supportRow = true := by
  decide +kernel

theorem supportTests : (between 1 28).all supportRow = true := by
  have split : between 1 28 =
      between 1 7 ++
      between 8 14 ++
      between 15 21 ++
      between 22 28 := by decide +kernel
  rw [split]
  simp only [List.all_append,
    supportTests_1_7,
    supportTests_8_14,
    supportTests_15_21,
    supportTests_22_28, Bool.and_true]

private theorem tailTests_29_35 : (between 29 35).all tailRow = true := by
  decide +kernel

private theorem tailTests_36_42 : (between 36 42).all tailRow = true := by
  decide +kernel

private theorem tailTests_43_49 : (between 43 49).all tailRow = true := by
  decide +kernel

private theorem tailTests_50_56 : (between 50 56).all tailRow = true := by
  decide +kernel

theorem tailTests : (between 29 56).all tailRow = true := by
  have split : between 29 56 =
      between 29 35 ++
      between 36 42 ++
      between 43 49 ++
      between 50 56 := by decide +kernel
  rw [split]
  simp only [List.all_append,
    tailTests_29_35,
    tailTests_36_42,
    tailTests_43_49,
    tailTests_50_56, Bool.and_true]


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

def checkDegree (i : Nat) := oneLog (2*h i) (H i + h 2)
def logBound := 693148*(D/10^6)
def correction := 1759*(D/10^4)

theorem auxiliary :
    lower (2*h 1) > 2*scale ∧ logBound*10^6 = 693148*D ∧ lower logBound > 2*scale ∧
    correction*10^4 = 1759*D ∧
    (between 2 29).all checkDegree = true ∧
    oneLog (2*h 1 + h 2) (3*h 1 - h 2) = true ∧
    twoLogs (2*h 29) (2*h 29) (2*H 29 + h 1 + h 2 + correction - logBound) = true := by
  decide +kernel

def pairedTest (a c : Nat) : Bool :=
  let t := if a < 110 then h (a-1) + 7*h a / 4 else 0
  let bonus := credit (c-1) (a-1) + credit c (a-1)
  twoLogs (2*h a) (t+h c) (H a + H c + h 1 + h 2 + bonus)

def row (a : Nat) : Bool :=
  4*(h a / 4) == h a && (between 2 (min (a-1) 28)).all (pairedTest a)

private theorem paired_3_8 : (between 3 8).all row = true := by
  decide +kernel

private theorem paired_9_14 : (between 9 14).all row = true := by
  decide +kernel

private theorem paired_15_20 : (between 15 20).all row = true := by
  decide +kernel

private theorem paired_21_26 : (between 21 26).all row = true := by
  decide +kernel

private theorem paired_27_32 : (between 27 32).all row = true := by
  decide +kernel

private theorem paired_33_38 : (between 33 38).all row = true := by
  decide +kernel

private theorem paired_39_44 : (between 39 44).all row = true := by
  decide +kernel

private theorem paired_45_50 : (between 45 50).all row = true := by
  decide +kernel

private theorem paired_51_56 : (between 51 56).all row = true := by
  decide +kernel

private theorem paired_57_62 : (between 57 62).all row = true := by
  decide +kernel

private theorem paired_63_68 : (between 63 68).all row = true := by
  decide +kernel

private theorem paired_69_74 : (between 69 74).all row = true := by
  decide +kernel

private theorem paired_75_80 : (between 75 80).all row = true := by
  decide +kernel

private theorem paired_81_86 : (between 81 86).all row = true := by
  decide +kernel

private theorem paired_87_92 : (between 87 92).all row = true := by
  decide +kernel

private theorem paired_93_98 : (between 93 98).all row = true := by
  decide +kernel

private theorem paired_99_104 : (between 99 104).all row = true := by
  decide +kernel

private theorem paired_105_110 : (between 105 110).all row = true := by
  decide +kernel

theorem paired : (between 3 110).all row = true := by
  have split : between 3 110 =
      between 3 8 ++
      between 9 14 ++
      between 15 20 ++
      between 21 26 ++
      between 27 32 ++
      between 33 38 ++
      between 39 44 ++
      between 45 50 ++
      between 51 56 ++
      between 57 62 ++
      between 63 68 ++
      between 69 74 ++
      between 75 80 ++
      between 81 86 ++
      between 87 92 ++
      between 93 98 ++
      between 99 104 ++
      between 105 110 := by decide +kernel
  rw [split]
  simp only [List.all_append,
    paired_3_8,
    paired_9_14,
    paired_15_20,
    paired_21_26,
    paired_27_32,
    paired_33_38,
    paired_39_44,
    paired_45_50,
    paired_51_56,
    paired_57_62,
    paired_63_68,
    paired_69_74,
    paired_75_80,
    paired_81_86,
    paired_87_92,
    paired_93_98,
    paired_99_104,
    paired_105_110, Bool.and_true]

/-- Signed Taylor polynomial at the negative argument, using positive
intermediate values for 0 < u/v < 1 and j from 0 through 19. -/
def reciprocal (u v : Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | j+1 =>
    let (a,d) := reciprocal u v j
    let e := d * v * (19-j)
    (e - a*u, e)

def num := 10508812597
def den := 10937500000

theorem finalTests :
    0 < num ∧ num < den ∧ (28*cumulative h 28 + C)*den = 28*D*num ∧
    1307*(reciprocal num den 19).1 > 500*(reciprocal num den 19).2 ∧
    (200*(reciprocal 1759 10000 19).1)^200*386^7 >
      (193*(reciprocal 1759 10000 19).2)^200*7^7 ∧
    (cumulative h 15) < D ∧
    (reciprocal (cumulative h 15) D 19).2^16 <
      1032649 * (reciprocal (cumulative h 15) D 19).1^16 := by
  decide +kernel

#print axioms data
#print axioms supportTests
#print axioms tailTests
#print axioms auxiliary
#print axioms paired
#print axioms finalTests
end IrvingLeather.TwoWay
