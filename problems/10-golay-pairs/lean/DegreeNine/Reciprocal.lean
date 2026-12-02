import DegreeNine.RootSwap

namespace DegreeNineReciprocal
open QuarticBlock FilterLanguage BlockFilterCore Golay RootSwapFive

private def turn (neg : Bool) (p : Int × Int) : Int × Int :=
  if neg then (-p.2,p.1) else (p.2,-p.1)
private def back (neg : Bool) (p : Int × Int) := turn (!neg) p

def first (neg : Bool) (x y : Row) : Row := fun i => (turn neg (x i,y i)).1
def second (neg : Bool) (x y : Row) : Row := fun i => (turn neg (x i,y i)).2

/-- Certify a signed row swap coefficient-by-coefficient on the two basis
vectors. The finite checks include all ten taps. -/
def compatible (w v : List Nat) (neg : Bool) : Bool :=
  (List.range 10).all fun k =>
    [(1,0),(0,1)].all fun p : Int × Int =>
      decide (tap (scheme 20 9 2 w) k p %5 = tap (scheme 20 9 2 v) k (back neg p) %5)

private theorem mulMod (a b t : Int) (h : a%5=b%5) : (a*t)%5=(b*t)%5 := by
  rw [Int.mul_emod a t 5,Int.mul_emod b t 5,h]

private theorem linear (s : Scheme) (k : Nat) (p : Int × Int) :
    tap s k p = tap s k (1,0)*p.1 + tap s k (0,1)*p.2 := by
  simp [BlockFilterCore.tap,Int.neg_mul,Int.sub_eq_add_neg]

private theorem linearBack (s : Scheme) (neg : Bool) (k : Nat) (p : Int × Int) :
    tap s k (back neg p) = tap s k (back neg (1,0))*p.1 + tap s k (back neg (0,1))*p.2 := by
  cases neg <;> simp [back,turn,BlockFilterCore.tap,Int.neg_mul,Int.mul_neg,Int.sub_eq_add_neg] <;> omega

private theorem coeff (w v : List Nat) (neg : Bool) (ok : compatible w v neg=true)
    (k : Nat) (hk : k<10) (p : Int × Int) :
    tap (scheme 20 9 2 w) k p %5 = tap (scheme 20 9 2 v) k (back neg p) %5 := by
  have h := List.all_eq_true.mp ok k (List.mem_range.mpr hk)
  have a := of_decide_eq_true (List.all_eq_true.mp h (1,0) (by simp))
  have b := of_decide_eq_true (List.all_eq_true.mp h (0,1) (by simp))
  rw [linear, linearBack]
  rw [Int.add_emod (_*_) (_*_) 5]
  rw [mulMod _ _ p.1 a,mulMod _ _ p.2 b]
  exact (Int.add_emod _ _ _).symm

private theorem sumMod (l : List Nat) (f g : Nat → Int) (eq : ∀ i∈l, f i%5=g i%5) :
    (l.map f).sum%5=(l.map g).sum%5 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Int.add_emod (f i) ((l.map f).sum) 5,Int.add_emod (g i) ((l.map g).sum) 5,
      eq i (by simp),ih (fun j hj => eq j (by simp [hj]))]

private theorem backLookup (neg : Bool) (h : List (Int × Int)) (d : Int × Int) (k : Nat) :
    ((back neg d::h.map (back neg))[k]?.getD (0,0)) = back neg ((d::h)[k]?.getD (0,0)) := by
  change (((d::h).map (back neg))[k]?.getD (0,0))=_
  rw [List.getElem?_map]
  cases (d::h)[k]? <;> cases neg <;> rfl

private theorem signed (w v : List Nat) (neg : Bool) (ok : compatible w v neg=true)
    (h : List (Int × Int)) (d : Int × Int) :
    signedCoeff (scheme 20 9 2 w) h d %5 =
    signedCoeff (scheme 20 9 2 v) (h.map (back neg)) (back neg d)%5 := by
  unfold signedCoeff
  apply sumMod
  intro i hi; rw [backLookup]
  exact coeff _ _ _ ok i (List.mem_range.mp hi) _

private theorem undo (neg : Bool) (xs : List (Int × Int)) :
    (xs.map (turn neg)).map (back neg)=xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons,ih]
    cases p; cases neg <;> simp [turn,back]

private theorem turned (n : Nat) (neg : Bool) (x y : Row) :
    rowPairs n (first neg x y) (second neg x y) = (rowPairs n x y).map (turn neg) := by
  cases neg <;> simp [rowPairs,first,second,turn,List.map_map,Function.comp_def]

theorem change_equation (w v : List Nat) (neg : Bool) (ok : compatible w v neg=true)
    (n : Nat) (x y : Row) (he : equation (scheme 20 9 2 v) n x y) :
    equation (scheme 20 9 2 w) n (first neg x y) (second neg x y) := by
  intro h d rest cut
  have z:=congrArg (List.map (back neg)) cut
  rw [turned,List.map_append,undo,List.map_replicate] at z
  have zero : back neg (0,0)=(0,0) := by cases neg <;> decide
  rw [zero,List.map_append,List.map_reverse,List.map_cons] at z
  change signedCoeff (scheme 20 9 2 w) h d%5=0
  rw [signed w v neg ok]
  exact he _ _ _ z

theorem change_rows (n : Nat) (neg : Bool) (x y : Row) (hx : binary n x) (hy : binary n y)
    (hc : complementary n x y) :
    binary n (first neg x y) ∧ binary n (second neg x y) ∧
    complementary n (first neg x y) (second neg x y) := by
  have swap : complementary n y x := fun k hk hn => by rw [Int.add_comm]; exact hc k hk hn
  cases neg
  · exact ⟨hy,neg_binary n x hx,neg_complementary n y x swap⟩
  · refine ⟨neg_binary n y hy,hx,?_⟩
    intro k hk hn
    rw [Int.add_comm]; exact neg_complementary n x y hc k hk hn

#print axioms change_equation
#print axioms change_rows
end DegreeNineReciprocal
