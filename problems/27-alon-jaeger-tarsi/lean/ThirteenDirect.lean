import SplitCertificate
import ThirteenWeights

set_option maxRecDepth 100000
set_option maxHeartbeats 90000000

namespace AJTThirteenKernel
open AJTSplit

/-- Contribution to the weight-(1,w) or weight-(2,w) cell. -/
def momentCell (k u v : Nat) : Int :=
  if u == 1 then 12 * moment13 k v 1 else if u == 2 then moment13 k v 2 else 0

/-- All weakly increasing tuples of the given length and sum whose entries
are at least start. Filling the last entry by the remaining sum avoids
enumerating unused tails. -/
def partitions : Nat → Nat → Nat → List (List Nat)
  | 0, rem, _ => if rem == 0 then [[]] else []
  | 1, rem, start => if start ≤ rem then [[rem]] else []
  | len+2, rem, start =>
    ((List.range (rem/(len+2)+1)).filter fun a => start ≤ a).flatMap fun a =>
      (partitions (len+1) (rem-a) a).map (a :: ·)

structure Shape where
  z : Nat
  s : Nat
  t : Nat
  ratios : List Nat

def shapesAt (z : Nat) : List Shape :=
  ((pairs (13-z)).filter fun (s,t) =>
    s+t ≤ 13-z && t < 13-z).flatMap fun (s,t) =>
    ((partitions 4 (13-z-s-t) 0).filter fun r => r.all (· < 13-z)).map
      fun r => ⟨z,s,t,r⟩

/-- Deleting any one selected ratio leaves the other three sorted.
The sorted two endpoint counts start the five-entry signature. -/
def permitted (h : Shape) : Bool :=
  h.ratios.all fun r => (13-h.z-r != 5) ||
    allowed13.contains ([h.s,h.t] ++ h.ratios.erase r)

def shapeTerm (k : Nat) (h : Shape) : Term :=
  let f := fun r o => moment13 k (13-h.z-r) o
  ⟨-4*(f h.s 1 + f h.t 1 + (h.ratios.map (fun r => f r 2)).sum),78⟩

def table := (List.range 14).map fun i => (List.range 14).map (krav 13 i)
def kval (i j : Nat) := (table.getD i []).getD j 0

def cellCoeff (k a b : Nat) : Int :=
  let start := (if k == 0 && a == 13 && b == 13 then scale13 else 0) -
    margin13 k a - (if a == b then 0 else margin13 k b)
  let base := if k == 1 then start - dual13 a b * 5^13 else
    (pairs 13).foldl (fun acc (i,j) => if dual13 i j == 0 then acc else
      acc + dual13 i j * (kval i a * kval j b +
        (if a == b then 0 else kval i b * kval j a))) start
  base + momentCell k a b + (if a == b then 0 else momentCell k b a)

def rowBound (k a : Nat) : Int :=
  margin13 k a * shell 13 a + ((List.range (14-a)).map fun delta =>
    let b := a+delta
    if a == 0 then (if b == 0 then cellCoeff k a b else 0)
    else if zeros13.contains (k,a,b) then 0
    else penalty ⟨cellCoeff k a b,min (shell 13 a) (shell 13 b)⟩).sum

def profile (z : Nat) : Int :=
  (([0,1] : List Nat).map fun k =>
    (((shapesAt z).filter fun h => k == 1 || permitted h).map
      (fun h => penalty (shapeTerm k h))).sum).sum

private theorem add_eq {a b c d : Int} (h : a=b) (g : c=d) : a+c=b+d := by rw [h,g]
private theorem step0 : rowBound 0 0 = 233887255591571128903654064 := by rfl
private theorem step1 : rowBound 0 1 = -2508374059499595787292 := by rfl
private theorem step2 : rowBound 0 2 = 532039778112339822624 := by rfl
private theorem step3 : rowBound 0 3 = -95345588160766669440 := by rfl
private theorem step4 : rowBound 0 4 = 129114948567298453760 := by rfl
private theorem step5 : rowBound 0 5 = -590434162203860941824 := by rfl
private theorem step6 : rowBound 0 6 = -10035808219447296 := by rfl
private theorem step7 : rowBound 0 7 = -665272077903330213888 := by rfl
private theorem step8 : rowBound 0 8 = 1527137644603011301376 := by rfl
private theorem step9 : rowBound 0 9 = 1691603702721262387200 := by rfl
private theorem step10 : rowBound 0 10 = -1185074862018898427904 := by rfl
private theorem step11 : rowBound 0 11 = -4805635450581741993984 := by rfl
private theorem step12 : rowBound 0 12 = -1489729136727601184768 := by rfl
private theorem step13 : rowBound 0 13 = 9161463776974339047424 := by rfl
private theorem step14 : rowBound 1 0 = 0 := by rfl
private theorem step15 : rowBound 1 1 = 5858766259915814794900 := by rfl
private theorem step16 : rowBound 1 2 = -78483663199359156960 := by rfl
private theorem step17 : rowBound 1 3 = -2564233170106611374781696 := by rfl
private theorem step18 : rowBound 1 4 = -1280899410431537754274560 := by rfl
private theorem step19 : rowBound 1 5 = -4398894321387201385491456 := by rfl
private theorem step20 : rowBound 1 6 = -19272558864046486919331840 := by rfl
private theorem step21 : rowBound 1 7 = -46404125819119860982874112 := by rfl
private theorem step22 : rowBound 1 8 = -79375906431599582948622336 := by rfl
private theorem step23 : rowBound 1 9 = -73714455969588929301053440 := by rfl
private theorem step24 : rowBound 1 10 = -18859519493169925534515200 := by rfl
private theorem step25 : rowBound 1 11 = 20574021151619413027323904 := by rfl
private theorem step26 : rowBound 1 12 = -4377790184239528163672064 := by rfl
private theorem step27 : rowBound 1 13 = -4220312049354172643934208 := by rfl
private theorem step28 : profile 0 = -192192 := by rfl
private theorem step29 : profile 1 = 0 := by rfl
private theorem step30 : profile 2 = 0 := by rfl
private theorem step31 : profile 3 = 0 := by rfl
private theorem step32 : profile 4 = 0 := by rfl
private theorem step33 : profile 5 = 0 := by rfl
private theorem step34 : profile 6 = 0 := by rfl
private theorem step35 : profile 7 = 0 := by rfl
private theorem step36 : profile 8 = 0 := by rfl
private theorem step37 : profile 9 = 0 := by rfl
private theorem step38 : profile 10 = 0 := by rfl
private theorem step39 : profile 11 = 0 := by rfl
private theorem step40 : profile 12 = 0 := by rfl
private theorem step41 : profile 13 = 0 := by rfl

def total := ((List.range 2).flatMap fun k => (List.range 14).map (rowBound k)).sum + ((List.range 14).map profile).sum
private theorem expandTotal (f : Nat → Nat → Int) (g : Nat → Int) :
    ((List.range 2).flatMap fun k => (List.range 14).map (f k)).sum + ((List.range 14).map g).sum =
    (f 0 0 + (f 0 1 + (f 0 2 + (f 0 3 + (f 0 4 + (f 0 5 + (f 0 6 + (f 0 7 + (f 0 8 + (f 0 9 + (f 0 10 + (f 0 11 + (f 0 12 + (f 0 13 + (f 1 0 + (f 1 1 + (f 1 2 + (f 1 3 + (f 1 4 + (f 1 5 + (f 1 6 + (f 1 7 + (f 1 8 + (f 1 9 + (f 1 10 + (f 1 11 + (f 1 12 + (f 1 13 + 0)))))))))))))))))))))))))))) + (g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + (g 10 + (g 11 + (g 12 + (g 13 + 0)))))))))))))) := by rfl

theorem cert13 : total = lower13 := by
  -- Align the closed equalities with the two right-associated sums.
  have h := add_eq (add_eq step0 (add_eq step1 (add_eq step2 (add_eq step3
      (add_eq step4 (add_eq step5 (add_eq step6 (add_eq step7
      (add_eq step8 (add_eq step9 (add_eq step10 (add_eq step11
      (add_eq step12 (add_eq step13 (add_eq step14 (add_eq step15
      (add_eq step16 (add_eq step17 (add_eq step18 (add_eq step19
      (add_eq step20 (add_eq step21 (add_eq step22 (add_eq step23
      (add_eq step24 (add_eq step25 (add_eq step26 (add_eq step27 (rfl : (0:Int) = 0)))))))))))))))))))))))))))))
      (add_eq step28 (add_eq step29 (add_eq step30 (add_eq step31
      (add_eq step32 (add_eq step33 (add_eq step34 (add_eq step35
      (add_eq step36 (add_eq step37 (add_eq step38 (add_eq step39
      (add_eq step40 (add_eq step41 (rfl : (0:Int) = 0)))))))))))))))
  exact (expandTotal rowBound profile).trans h
#print axioms cert13
end AJTThirteenKernel
