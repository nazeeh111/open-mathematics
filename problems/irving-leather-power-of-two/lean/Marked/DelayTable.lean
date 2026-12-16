import Std

/-!
# Finite arithmetic of the meeting-time bound

The first 24 nonzero triples are (h, g, b) in trillionths. The last weight is the
constant C of the tail in the same units. The denominator used for all
linear tests clears the tail formulas through degree 112. Exactness is
tested explicitly before using the divisions.

All checks are kernel reductions. The interpretation of the Taylor lower
bounds and the extension to arbitrary indices are in the paper.
-/
namespace IrvingLeather.DelayTable

set_option maxHeartbeats 0
set_option maxRecDepth 18000

def table : List (Nat × Nat × Nat) :=
  [ (0, 0, 0),
    (346574590280, 0, 0),
    (155952573429, 0, 0),
    (99297037324, 69797624897, 0),
    (66900633195, 48200022811, 29499410427),
    (46694417569, 31129611713, 58998822854),
    (33779743250, 18867017108, 74563628710),
    (25918853862, 10354048005, 81126238533),
    (21313906562, 9620953038, 64299923686),
    (17645184689, 8211676135, 57709033259),
    (14830953845, 8211676135, 48044508306),
    (12557722006, 7380698003, 46752399319),
    (10695081951, 5884605432, 47856430869),
    (9182637717, 5076799649, 46112005977),
    (7925918966, 3820080898, 47082967559),
    (6906714591, 3392407093, 42895943963),
    (6071585641, 3129282925, 38770010086),
    (5361870400, 2419567684, 38956990295),
    (4769658696, 2185286716, 35928740106),
    (4265518912, 1817429939, 34531335103),
    (3844370269, 1934329820, 30134336399),
    (3476269501, 1566229052, 30158625770),
    (3154595667, 1244555218, 29814814372),
    (2873114861, 963074412, 29149329142),
    (2628992367, 932788820, 27133178593) ]

def factor := 2000 * 8459186303771933270031071135011330564571916235200
def D := factor * 10^12
def C := factor * 1465038653622
def h (i : Nat) : Nat :=
  if i ≤ 24 then factor * (table.getD i (0,0,0)).1 else C / (i * (i-1))
def g (i : Nat) : Nat :=
  if i ≤ 24 then factor * (table.getD i (0,0,0)).2.1 else h i / 2
def b (i : Nat) : Nat :=
  if i ≤ 24 then factor * (table.getD i (0,0,0)).2.2 else (414*i-1000)*h i/1000
def p (i : Nat) := h i - g i

def cumulative (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cumulative f i + f (i+1)
def G := cumulative g
def H := cumulative (fun i => (i+1)*h i + b i)
def A (j : Nat) := if j = 1 then 4*h 1 else H j + h 1 + h 2
def T (i : Nat) := if i = 2 then h 1 + h 2 else h (i-1) + 2*h i

def between (a b : Nat) := (List.range (b+1-a)).map (· + a)

def checkTail (i : Nat) : Bool :=
  h i * (i*(i-1)) == C && h i == 2*g i && 1000*b i == (414*i-1000)*h i

theorem data :
    0 < factor ∧ table.length = 25 ∧ (between 25 112).all checkTail = true ∧
    (between 1 24).all (fun i => h i ≥ h (i+1)) = true ∧ 0 < h 25 ∧
    (between 1 25).all (fun i => h i ≥ g i) = true ∧
    g 1 + g 2 + b 1 + b 2 + b 3 = 0 ∧ 1414^2 < 2*1000^2 ∧ 414*24 > 2000 ∧
    1414*C*(25^2-1) > 2000*D*25^2 ∧ 2*b 25 ≤ G 24 := by
  decide +kernel

def lowerRanks (i : Nat) : Bool := b i ≤ (i-3)*h 2
def monotoneEnds (i : Nat) : Bool := 2*p i ≥ g 25 && h 49 ≤ g i
def positiveEntries (i j : Nat) : Bool :=
  b i + (i+1)*p i + G (j-1) ≤ 2*j*p i + G (i-1)
def earlyEntry (i j : Nat) : Bool :=
  b i + b j ≤ G (i-1) + (j-i)*p i + (i-j)*p j

def positiveRow (i : Nat) : Bool := (between 3 25).all (positiveEntries i)
def earlyRow (i : Nat) : Bool := (between 3 25).all (earlyEntry i)

theorem endpoints :
    (between 3 25).all lowerRanks = true ∧
    (between 3 24).all monotoneEnds = true := by
  decide +kernel

private theorem positive_3_8 : (between 3 8).all positiveRow = true := by
  decide +kernel

private theorem positive_9_14 : (between 9 14).all positiveRow = true := by
  decide +kernel

private theorem positive_15_20 : (between 15 20).all positiveRow = true := by
  decide +kernel

private theorem positive_21_26 : (between 21 26).all positiveRow = true := by
  decide +kernel

private theorem positive_27_32 : (between 27 32).all positiveRow = true := by
  decide +kernel

private theorem positive_33_38 : (between 33 38).all positiveRow = true := by
  decide +kernel

private theorem positive_39_44 : (between 39 44).all positiveRow = true := by
  decide +kernel

private theorem positive_45_48 : (between 45 48).all positiveRow = true := by
  decide +kernel

theorem positive : (between 3 48).all positiveRow = true := by
  have split : between 3 48 =
      between 3 8 ++
      between 9 14 ++
      between 15 20 ++
      between 21 26 ++
      between 27 32 ++
      between 33 38 ++
      between 39 44 ++
      between 45 48 := by decide +kernel
  rw [split]
  simp only [List.all_append,
    positive_3_8,
    positive_9_14,
    positive_15_20,
    positive_21_26,
    positive_27_32,
    positive_33_38,
    positive_39_44,
    positive_45_48, Bool.and_true]

private theorem early_3_8 : (between 3 8).all earlyRow = true := by
  decide +kernel

private theorem early_9_14 : (between 9 14).all earlyRow = true := by
  decide +kernel

private theorem early_15_20 : (between 15 20).all earlyRow = true := by
  decide +kernel

private theorem early_21_25 : (between 21 25).all earlyRow = true := by
  decide +kernel

theorem early : (between 3 25).all earlyRow = true := by
  have split : between 3 25 =
      between 3 8 ++
      between 9 14 ++
      between 15 20 ++
      between 21 25 := by decide +kernel
  rw [split]
  simp only [List.all_append,
    early_3_8,
    early_9_14,
    early_15_20,
    early_21_25, Bool.and_true]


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

def singleTest (i : Nat) := oneLog (2*h i) (H i + h 2)
def pairedTest (i j : Nat) :=
  twoLogs (2*h i) (T i + h j) (H i + A j - (if i = 2 then h 1 else 0))
def row (i : Nat) := (between 1 (min (i-1) 24)).all (pairedTest i)
def logBound := 693148*(D/10^6)

theorem auxiliary :
    lower (2*h 1) > 2*scale ∧ logBound*10^6 = 693148*D ∧ lower logBound > 2*scale ∧
    (between 2 25).all singleTest = true ∧
    twoLogs (2*h 2) (T 2) (H 2 + A 2 - h 1) = true ∧
    twoLogs (2*h 25) (2*h 25) (2*H 25 + h 1 + h 2 - logBound) = true ∧
    oneLog (2*h 112) (H 112 - h 1) = true := by
  decide +kernel

private theorem pairs_2_6 : (between 2 6).all row = true := by
  decide +kernel

private theorem pairs_7_11 : (between 7 11).all row = true := by
  decide +kernel

private theorem pairs_12_16 : (between 12 16).all row = true := by
  decide +kernel

private theorem pairs_17_21 : (between 17 21).all row = true := by
  decide +kernel

private theorem pairs_22_26 : (between 22 26).all row = true := by
  decide +kernel

private theorem pairs_27_31 : (between 27 31).all row = true := by
  decide +kernel

private theorem pairs_32_36 : (between 32 36).all row = true := by
  decide +kernel

private theorem pairs_37_41 : (between 37 41).all row = true := by
  decide +kernel

private theorem pairs_42_46 : (between 42 46).all row = true := by
  decide +kernel

private theorem pairs_47_51 : (between 47 51).all row = true := by
  decide +kernel

private theorem pairs_52_56 : (between 52 56).all row = true := by
  decide +kernel

private theorem pairs_57_61 : (between 57 61).all row = true := by
  decide +kernel

private theorem pairs_62_66 : (between 62 66).all row = true := by
  decide +kernel

private theorem pairs_67_71 : (between 67 71).all row = true := by
  decide +kernel

private theorem pairs_72_76 : (between 72 76).all row = true := by
  decide +kernel

private theorem pairs_77_81 : (between 77 81).all row = true := by
  decide +kernel

private theorem pairs_82_86 : (between 82 86).all row = true := by
  decide +kernel

private theorem pairs_87_91 : (between 87 91).all row = true := by
  decide +kernel

private theorem pairs_92_96 : (between 92 96).all row = true := by
  decide +kernel

private theorem pairs_97_101 : (between 97 101).all row = true := by
  decide +kernel

private theorem pairs_102_106 : (between 102 106).all row = true := by
  decide +kernel

private theorem pairs_107_111 : (between 107 111).all row = true := by
  decide +kernel

theorem pairs : (between 2 111).all row = true := by
  have split : between 2 111 =
      between 2 6 ++
      between 7 11 ++
      between 12 16 ++
      between 17 21 ++
      between 22 26 ++
      between 27 31 ++
      between 32 36 ++
      between 37 41 ++
      between 42 46 ++
      between 47 51 ++
      between 52 56 ++
      between 57 61 ++
      between 62 66 ++
      between 67 71 ++
      between 72 76 ++
      between 77 81 ++
      between 82 86 ++
      between 87 91 ++
      between 92 96 ++
      between 97 101 ++
      between 102 106 ++
      between 107 111 := by decide +kernel
  rw [split]
  simp only [List.all_append,
    pairs_2_6,
    pairs_7_11,
    pairs_12_16,
    pairs_17_21,
    pairs_22_26,
    pairs_27_31,
    pairs_32_36,
    pairs_37_41,
    pairs_42_46,
    pairs_47_51,
    pairs_52_56,
    pairs_57_61,
    pairs_62_66,
    pairs_67_71,
    pairs_72_76,
    pairs_77_81,
    pairs_82_86,
    pairs_87_91,
    pairs_92_96,
    pairs_97_101,
    pairs_102_106,
    pairs_107_111, Bool.and_true]

def num := 3894660891137
def den := 4000000000000

/-- Exact Horner recursion for the Taylor polynomial of exp(-num/den).
Since 0 < num/den < 1, all intermediate fractions belong to [0,1]. -/
def negExp : Nat → Nat × Nat
  | 0 => (1, 1)
  | j+1 =>
    let (a,d) := negExp j
    let e := d * den * (19-j)
    (e - a*num, e)

theorem base :
    0 < num ∧ num < den ∧ (24*cumulative h 24 + C)*den = 24*D*num ∧
    331*(negExp 19).1 > 125*(negExp 19).2 := by
  decide +kernel

#print axioms data
#print axioms endpoints
#print axioms positive
#print axioms early
#print axioms auxiliary
#print axioms pairs
#print axioms base
end IrvingLeather.DelayTable
