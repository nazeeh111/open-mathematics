import Std

/-!
# Arithmetic for the initial-swap branching estimate

The 38 rows give h, g, b and r in trillionths, followed by k in units.
A common denominator clears the divisions in the formulas through
degree 152. All checks use natural numbers and kernel reduction.

The analytic estimates and their relation to these tests, in particular
the signs of the Taylor remainders, are proved in the paper.
-/
namespace IrvingLeather.BranchTable

set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table : List (Nat × Nat × Nat × Nat × Nat) :=
  [ (0, 0, 0, 0, 0),
    (346574790280, 0, 0, 150369987435, 4),
    (146232797687, 0, 0, 106129520712, 5),
    (92600771301, 54927212729, 0, 21763803329, 5),
    (63700055464, 38379470762, 27463595364, 17271427652, 7),
    (46230855270, 24320567372, 46653330745, 17271427652, 9),
    (33376855126, 16821624257, 58813614432, 12504736054, 11),
    (25287882432, 10407352038, 67224426560, 10353113388, 12),
    (20257872401, 8316387545, 63053419863, 8532734855, 14),
    (16948674855, 8316387545, 52809927460, 5702673815, 16),
    (14220380779, 7291218336, 47827603457, 3978670154, 18),
    (12016763491, 6813087472, 44738686503, 2635535868, 20),
    (10195839778, 5486464084, 44865196979, 2174042391, 21),
    (8691423421, 4533229648, 44539921527, 1737025280, 23),
    (7453324508, 3807715340, 42352034380, 1649960260, 25),
    (6505152489, 2859543321, 42514140552, 1063156424, 27),
    (5742667100, 2336123364, 40532747545, 1063156424, 29),
    (5095599215, 2336123364, 35579919863, 706868077, 30),
    (4548848055, 2023106787, 33552912913, 706868077, 32),
    (4106981245, 1840366421, 31495519767, 659721229, 34),
    (3714787438, 1621983783, 29852593177, 659721229, 36),
    (3369420399, 1465562729, 28248097399, 659721229, 38),
    (3066447430, 1447185963, 25817629032, 659721229, 39),
    (2797329125, 1367557465, 24508614693, 659721229, 41),
    (2557892317, 1294791460, 23279704871, 659721229, 43),
    (2343101628, 1175039946, 22741160426, 659721229, 45),
    (2162742052, 1019324446, 22526342009, 659721229, 47),
    (1999368581, 987815187, 21347335147, 659721229, 48),
    (1862915639, 964514418, 20261663414, 546892830, 50),
    (1758082031, 903956939, 19885015315, 537280387, 52),
    (1645599741, 834607850, 19546648360, 523074925, 54),
    (1547392526, 790204943, 19032221235, 485542258, 56),
    (1459194323, 735601342, 18744510415, 451947656, 57),
    (1375919847, 692141115, 18278747785, 432465516, 59),
    (1299813925, 652418195, 17814131138, 400430933, 61),
    (1227565348, 583212888, 17776547826, 397387664, 63),
    (1163827105, 576307132, 16976585921, 340555176, 65),
    (1106404419, 543290650, 16623686209, 316148971, 66),
    (1052952874, 543290650, 15908993007, 262697426, 68) ]

def factor := 5000 * 749502901196827228266820481792118993292919127408542808267329424000
def D := factor * 10^12
def C := factor * 1463942107496
def eps := 94 * (D/1000)
def reward := 129 * (D/1000)

def entry (i : Nat) := table.getD i (0,0,0,0,68)
def h (i : Nat) : Nat :=
  if i ≤ 38 then factor * (entry i).1 else C / (i * (i-1))
def g (i : Nat) : Nat :=
  if i ≤ 38 then factor * (entry i).2.1 else h i / 2
def b (i : Nat) : Nat :=
  if i ≤ 38 then factor * (entry i).2.2.1 else (414*i-230)*h i/1000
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
  r i == 0 && k i == 68

def checkRow (i : Nat) : Bool :=
  h i ≥ h (i+1) && h i ≥ g i && r i ≥ r (i+1) && k i ≤ k (i+1) &&
  2*p i ≥ 2*r i + g 39

theorem data :
    0 < factor ∧ table.length = 39 ∧ (between 39 152).all checkTail = true ∧
    (between 1 38).all checkRow = true ∧ 0 < h 39 ∧
    (between 3 38).all (fun i => g i ≥ g (i+1)) = true ∧ 4 ≤ k 1 ∧
    g 1 + g 2 + b 1 + b 2 + b 3 = 0 ∧ 10*h 3 ≤ D ∧
    34657*D ≤ 100000*h 1 ∧ 100000*h 1 ≤ 34658*D ∧
    1462*D ≤ 10000*h 2 ∧ 10000*h 2 ≤ 1463*D ∧
    1000*reward = 129*D ∧ 1000*eps = 94*D ∧ eps ≤ reward ∧ 100*reward ≤ 13*D ∧
    p 2 ≥ r 2 + g 39 ∧ p 3 ≥ r 3 + g 39 ∧
    g 38 ≥ h 77 ∧ 76*G 38 ≥ 152*b 39 + C ∧
    414*38 > 460 ∧ 1414^2 < 2*1000^2 ∧ 1414*1460 > 2*1000^2 ∧
    (1414*38-730)^2 ≤ 2*38*37*1000^2 ∧
    1414*C ≥ 2070*D ∧ 77*C*38 ≥ (200+7*40)*D ∧ 77*C > 7*D := by
  decide +kernel

def support (i s : Nat) : Bool :=
  let lhs := 2*((s-max 4 (i+1))*p i + G (i-1))
  let rhs := 2*(b i + credit i s)
  let t := max (G (s-2)) (G (s/2-1) + G ((s+1)/2-1))
  let first := if i == 1 && s ≥ 5 then 2*reward else 0
  let special := if i == 2 then reward else reward - eps
  lhs ≥ rhs + t + first && (if (i == 2 || i == 3) && s ≥ 5 then
    decide (lhs ≥ rhs + 2*special + (2*G (s-3) - G (s-2))) else true)

def balancedTail (i j : Nat) : Bool :=
  b i + (i+1)*p i + G (j-1) ≤ 2*j*p i + G (i-1)

def supportRow (i : Nat) := (between (max 4 (i+1)) 78).all (support i)
def tailRow (i : Nat) := (between 3 38).all (balancedTail i)

private theorem supportTests_1_5 : (between 1 5).all supportRow = true := by
  decide +kernel

private theorem supportTests_6_10 : (between 6 10).all supportRow = true := by
  decide +kernel

private theorem supportTests_11_15 : (between 11 15).all supportRow = true := by
  decide +kernel

private theorem supportTests_16_20 : (between 16 20).all supportRow = true := by
  decide +kernel

private theorem supportTests_21_25 : (between 21 25).all supportRow = true := by
  decide +kernel

private theorem supportTests_26_30 : (between 26 30).all supportRow = true := by
  decide +kernel

private theorem supportTests_31_35 : (between 31 35).all supportRow = true := by
  decide +kernel

private theorem supportTests_36_38 : (between 36 38).all supportRow = true := by
  decide +kernel

theorem supportTests : (between 1 38).all supportRow = true := by
  have split : between 1 38 =
      between 1 5 ++
      between 6 10 ++
      between 11 15 ++
      between 16 20 ++
      between 21 25 ++
      between 26 30 ++
      between 31 35 ++
      between 36 38 := by decide +kernel
  rw [split]
  simp only [List.all_append,
    supportTests_1_5,
    supportTests_6_10,
    supportTests_11_15,
    supportTests_16_20,
    supportTests_21_25,
    supportTests_26_30,
    supportTests_31_35,
    supportTests_36_38, Bool.and_true]

private theorem tailTests_39_44 : (between 39 44).all tailRow = true := by
  decide +kernel

private theorem tailTests_45_50 : (between 45 50).all tailRow = true := by
  decide +kernel

private theorem tailTests_51_56 : (between 51 56).all tailRow = true := by
  decide +kernel

private theorem tailTests_57_62 : (between 57 62).all tailRow = true := by
  decide +kernel

private theorem tailTests_63_68 : (between 63 68).all tailRow = true := by
  decide +kernel

private theorem tailTests_69_74 : (between 69 74).all tailRow = true := by
  decide +kernel

private theorem tailTests_75_76 : (between 75 76).all tailRow = true := by
  decide +kernel

theorem tailTests : (between 39 76).all tailRow = true := by
  have split : between 39 76 =
      between 39 44 ++
      between 45 50 ++
      between 51 56 ++
      between 57 62 ++
      between 63 68 ++
      between 69 74 ++
      between 75 76 := by decide +kernel
  rw [split]
  simp only [List.all_append,
    tailTests_39_44,
    tailTests_45_50,
    tailTests_51_56,
    tailTests_57_62,
    tailTests_63_68,
    tailTests_69_74,
    tailTests_75_76, Bool.and_true]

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
def logBound := 693148*(D/10^6)
def correction := 1759*(D/10^4)

theorem auxiliary :
    lower (2*h 1) > 2*scale ∧ logBound*10^6 = 693148*D ∧ lower logBound > 2*scale ∧
    correction*10^4 = 1759*D ∧
    (between 2 39).all checkDegree = true ∧
    oneLog (2*h 39) (H 39 + h 2 - reward) = true ∧
    twoLogs (2*h 39) (2*h 39) (2*H 39 + h 1 + h 2 + correction - logBound) = true := by
  decide +kernel

def pairedTest (a c : Nat) : Bool :=
  let t := if a < 152 then h (a-1) + 9*h a / 5 else 0
  let bonus := credit (c-1) (a-1) + credit c (a-1)
  twoLogs (2*h a) (t+h c) (H a + H c + h 1 + h 2 + bonus)

def singletonTest (d t : Nat) : Bool :=
  let x := if d < 152 then 2*h d else 0
  oneLog (h t + x) (H t + 2*h 1 + h 2 + credit t (d-1) - reward)

def row (a : Nat) : Bool :=
  5*(h a / 5) == h a && (between 2 (min (a-1) 38)).all
    (fun c => pairedTest a c && singletonTest a c)

private theorem comparisons_3_7 : (between 3 7).all row = true := by
  decide +kernel

private theorem comparisons_8_12 : (between 8 12).all row = true := by
  decide +kernel

private theorem comparisons_13_17 : (between 13 17).all row = true := by
  decide +kernel

private theorem comparisons_18_22 : (between 18 22).all row = true := by
  decide +kernel

private theorem comparisons_23_27 : (between 23 27).all row = true := by
  decide +kernel

private theorem comparisons_28_32 : (between 28 32).all row = true := by
  decide +kernel

private theorem comparisons_33_37 : (between 33 37).all row = true := by
  decide +kernel

private theorem comparisons_38_42 : (between 38 42).all row = true := by
  decide +kernel

private theorem comparisons_43_47 : (between 43 47).all row = true := by
  decide +kernel

private theorem comparisons_48_52 : (between 48 52).all row = true := by
  decide +kernel

private theorem comparisons_53_57 : (between 53 57).all row = true := by
  decide +kernel

private theorem comparisons_58_62 : (between 58 62).all row = true := by
  decide +kernel

private theorem comparisons_63_67 : (between 63 67).all row = true := by
  decide +kernel

private theorem comparisons_68_72 : (between 68 72).all row = true := by
  decide +kernel

private theorem comparisons_73_77 : (between 73 77).all row = true := by
  decide +kernel

private theorem comparisons_78_82 : (between 78 82).all row = true := by
  decide +kernel

private theorem comparisons_83_87 : (between 83 87).all row = true := by
  decide +kernel

private theorem comparisons_88_92 : (between 88 92).all row = true := by
  decide +kernel

private theorem comparisons_93_97 : (between 93 97).all row = true := by
  decide +kernel

private theorem comparisons_98_102 : (between 98 102).all row = true := by
  decide +kernel

private theorem comparisons_103_107 : (between 103 107).all row = true := by
  decide +kernel

private theorem comparisons_108_112 : (between 108 112).all row = true := by
  decide +kernel

private theorem comparisons_113_117 : (between 113 117).all row = true := by
  decide +kernel

private theorem comparisons_118_122 : (between 118 122).all row = true := by
  decide +kernel

private theorem comparisons_123_127 : (between 123 127).all row = true := by
  decide +kernel

private theorem comparisons_128_132 : (between 128 132).all row = true := by
  decide +kernel

private theorem comparisons_133_137 : (between 133 137).all row = true := by
  decide +kernel

private theorem comparisons_138_142 : (between 138 142).all row = true := by
  decide +kernel

private theorem comparisons_143_147 : (between 143 147).all row = true := by
  decide +kernel

private theorem comparisons_148_152 : (between 148 152).all row = true := by
  decide +kernel

theorem comparisons : (between 3 152).all row = true := by
  have split : between 3 152 =
      between 3 7 ++
      between 8 12 ++
      between 13 17 ++
      between 18 22 ++
      between 23 27 ++
      between 28 32 ++
      between 33 37 ++
      between 38 42 ++
      between 43 47 ++
      between 48 52 ++
      between 53 57 ++
      between 58 62 ++
      between 63 67 ++
      between 68 72 ++
      between 73 77 ++
      between 78 82 ++
      between 83 87 ++
      between 88 92 ++
      between 93 97 ++
      between 98 102 ++
      between 103 107 ++
      between 108 112 ++
      between 113 117 ++
      between 118 122 ++
      between 123 127 ++
      between 128 132 ++
      between 133 137 ++
      between 138 142 ++
      between 143 147 ++
      between 148 152 := by decide +kernel
  rw [split]
  simp only [List.all_append,
    comparisons_3_7,
    comparisons_8_12,
    comparisons_13_17,
    comparisons_18_22,
    comparisons_23_27,
    comparisons_28_32,
    comparisons_33_37,
    comparisons_38_42,
    comparisons_43_47,
    comparisons_48_52,
    comparisons_53_57,
    comparisons_58_62,
    comparisons_63_67,
    comparisons_68_72,
    comparisons_73_77,
    comparisons_78_82,
    comparisons_83_87,
    comparisons_88_92,
    comparisons_93_97,
    comparisons_98_102,
    comparisons_103_107,
    comparisons_108_112,
    comparisons_113_117,
    comparisons_118_122,
    comparisons_123_127,
    comparisons_128_132,
    comparisons_133_137,
    comparisons_138_142,
    comparisons_143_147,
    comparisons_148_152, Bool.and_true]

/-- Signed Taylor polynomial at the negative argument, using positive
intermediate values for 0 < u/v < 1 and j from 0 through 19. -/
def reciprocal (u v : Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | j+1 =>
    let (a,d) := reciprocal u v j
    let e := d * v * (19-j)
    (e - a*u, e)

def num := 17970638595003
def den := 19000000000000

theorem finalTests :
    0 < num ∧ num < den ∧ (38*cumulative h 38 + C)*den = 38*D*num ∧
    103*(reciprocal num den 19).1 > 40*(reciprocal num den 19).2 ∧
    (200*(reciprocal 1759 10000 19).1)^200*386^7 >
      (193*(reciprocal 1759 10000 19).2)^200*7^7 := by
  decide +kernel

#print axioms data
#print axioms supportTests
#print axioms tailTests
#print axioms auxiliary
#print axioms comparisons
#print axioms finalTests
end IrvingLeather.BranchTable
