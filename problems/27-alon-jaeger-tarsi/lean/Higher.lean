import HigherWeights

namespace AJTHigher
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

-- Krawtchouk coefficients, by multiplication in increasing degrees.
def col (n w : Nat) : List Int :=
  (List.range n).foldl (fun a i =>
    let c : Int := if i < w then -1 else 4
    List.zipWith (fun x y => x+c*y) (a ++ [0]) (0::a)) [1]

def dot (a b : List Int) := (List.zipWith (· * ·) a b).sum

-- A test polynomial f is nonpositive on allowed nonzero evaluation weights.
-- goal = 0 denotes a bound for the fifth dual count, ±1 for ±W_n.
def test (n t d : Nat) (goal s num den : Int) (c : List Int) : Bool :=
  let f := fun a => dot (col n a) c
  let ok := (List.range (n-d)).all fun a => f (a+d) ≤ 0
  let coef := if goal == 0 then c.getD 5 0 == -s else
    decide (c.getD 5 0 ≥ 0 ∧ f n ≤ goal*s)
  let scale := if goal == 0 then s*5^t else s
  ok && coef && (c.drop 6).all (· ≥ 0) &&
    decide (s > 0 ∧ den > 0 ∧ den * (5^t*c.getD 0 0 - f 0) ≥ num*scale)

theorem ordinaryChecks :
    [test 8 5 2 (-1) 9375 (-1588) 3 poly8,
     test 10 6 2 (-1) 375000 (-1756) 1 poly10,
     test 13 5 7 0 1 792 1 poly13,
     test 15 6 8 0 3 8344 25 poly15,
     test 17 7 8 1 810000 6322 81 poly17,
     test 19 8 8 0 3041 1062396 3041 poly19,
     test 24 11 9 0 108277938704 108635489882 153107945 poly24,
     test 27 13 9 0 40542219353020 415001 1000 oneExtra] =
    List.replicate 8 true := by rfl

def I := List.range 17
def shell (i : Nat) : Int := (col 16 0).getD i 0

-- Use the ordered grid. The off-diagonal multipliers are shared between
-- orientations. Doubling the objective avoids all denominators.
def cost (i j : Nat) : Int :=
  if i == 0 || j == 0 then 0 else
  let a := min i j
  let b := max i j
  (if a == b then 2 else 1) * upper.getD ((a-1)*(34-a)/2 + (b-a)) 0

def orderRow (a : Nat) : Int :=
  let y := I.map fun j => dot (col 16 a) (I.map (fun i => cost i j))
  (I.map fun b =>
    let w := dot y (col 16 b) - rows.getD a 0 - rows.getD b 0
    let v := (if a+b == 5 then 10^30 else 0) - 5^16 * cost a b
    let hi := min (shell a) (shell b)
    if a+b == 0 then w+v else
      if a == 0 || b == 0 then 0 else
      (if a+b ≥ 9 && a+b < 32 then min 0 w * hi else 0) +
      (if a+b ≥ 5 then min 0 v * hi else 0)).sum

def order16 := 2 * dot rows (col 16 0) + (I.map orderRow).sum

theorem order16Check :
    order16 = 2 * 119326425090749302459555596771328 := by rfl

-- Local split inequalities for a closed relation plane.  The coset
-- containing zero is the lexicographically largest histogram.
def split (t l : Nat) (hists : List (List Int)) (y : List Int) : Int :=
  let b := 2*t+3-l
  let small := List.range (l+1)
  let outside := List.range (b+1)
  let h := hists.getLast?.getD []
  let p := y.drop ((l+1)*(b+1)) |>.take (l+1)
  let q := y.drop ((l+1)*(b+2))
  let k := fun i j => y.getD (i*(b+1)+j) 0
  let fixed := (small.map fun i =>
    p.getD i 0 * ((5^t * dot h (small.map fun a => (col l a).getD i 0)) / 5^l) +
    q.getD i 0 * 5^(t+3-l) * (col l 0).getD i 0).sum
  let primal := (small.map fun a =>
    let w := outside.map fun j => dot (col l a) (small.map fun i => k i j)
    (outside.map fun c =>
      let r := (if a+c == l+b then 10^30 else 0) - p.getD a 0 - dot w (col b c)
      if a+c == 0 then r else
        if a+c ≥ l+1 then min 0 r * min (5^t) ((col b 0).getD c 0) else 0).sum).sum
  let dual := (outside.map fun j =>
    let w := small.map fun i => 5^t * k i j - q.getD i 0
    if j == 0 then dot w h else
      (hists.map fun g =>
        if j ≥ 2 && (g.take (5-j)).all (· == 0) then
          min 0 (dot w g) * min (5^(t+1)) ((col b 0).getD j 0)
        else 0).sum).sum
  fixed + primal + dual

theorem sixA : split 6 6 hist0 y60 = 75460122498524787689100186484736 := by rfl
theorem sixB : split 7 6 hist0 y70 = 150485033992178441730166578970082 := by rfl
theorem sevenA : split 6 7 hist1 y61 = 29555008173208058880704378830848 := by rfl
theorem sevenB : split 8 7 hist1 y81 = 74863811252118528113628560752640 := by rfl
theorem sevenC : split 6 7 hist2 y62 = 25505955081054021806316641583104 := by rfl
theorem sevenD : split 8 7 hist2 y82 = 4100246646884034243217892311040 := by rfl

#print axioms ordinaryChecks
#print axioms order16Check
#print axioms sixA
#print axioms sixB
#print axioms sevenA
#print axioms sevenB
#print axioms sevenC
#print axioms sevenD
end AJTHigher
