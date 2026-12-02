import BlockFilterNorm

namespace RootSwapFive
open QuarticBlock FilterLanguage BlockFilterCore Golay

def scheme (width degree root : Nat) (w : List Nat) : Scheme :=
  ⟨width,degree,5,⟨root,w,0,0,0⟩⟩

private def flip (p : Int × Int) : Int × Int := (p.1,-p.2)

private theorem twice (z : List (Int × Int)) : (z.map flip).map flip=z := by
  induction z with
  | nil => rfl
  | cons p z ih => cases p; simp [flip,ih]

private theorem at_flip (h : List (Int × Int)) (d : Int × Int) (k : Nat) :
    ((flip d::h.map flip)[k]?.getD (0,0)) = flip ((d::h)[k]?.getD (0,0)) := by
  change (((d::h).map flip)[k]?.getD (0,0))=_
  rw [List.getElem?_map]
  cases (d::h)[k]? <;> rfl

private theorem tapFlip (w : List Nat) (width degree k : Nat) (v : Int × Int) :
    tap (scheme width degree 2 w) k v % 5 =
    tap (scheme width degree 3 w) k (flip v) % 5 := by
  change ((w[degree-k]?.getD 0 : Int)*v.1-2*(w[k]?.getD 0 : Int)*v.2)%5 =
    ((w[degree-k]?.getD 0 : Int)*v.1-3*(w[k]?.getD 0 : Int)*(-v.2))%5
  rw [Int.mul_neg,Int.mul_assoc,Int.mul_assoc]
  omega

private theorem sumMod (l : List Nat) (f g : Nat → Int) (eq : ∀ i, f i%5=g i%5) :
    (l.map f).sum%5=(l.map g).sum%5 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Int.add_emod (f i) ((l.map f).sum) 5,Int.add_emod (g i) ((l.map g).sum) 5,eq i,ih]

private theorem coeffFlip (w : List Nat) (width degree : Nat) (h : List (Int × Int)) (d : Int × Int) :
    signedCoeff (scheme width degree 2 w) h d %5 =
    signedCoeff (scheme width degree 3 w) (h.map flip) (flip d) %5 := by
  unfold signedCoeff
  apply sumMod
  intro i; rw [at_flip,tapFlip]

private theorem rowNeg (n : Nat) (x y : Row) : rowPairs n x (fun i => -y i)=(rowPairs n x y).map flip := by
  simp [rowPairs,List.map_map,Function.comp_def,flip]

theorem neg_binary (n : Nat) (y : Row) (hy : binary n y) : binary n (fun i => -y i) := by
  intro i hi; rcases hy i hi with a|a <;> simp [a]

theorem neg_complementary (n : Nat) (x y : Row) (hc : complementary n x y) :
    complementary n x (fun i => -y i) := by
  intro k hk hn
  simpa only [corr,Int.neg_mul_neg] using hc k hk hn

/-- The second field root (3) transfers to the first (2) by negating the
second signed input row, including every coefficient in the trailing padding. -/
theorem equation_three_to_two (width degree n : Nat) (w : List Nat) (x y : Row)
    (he : equation (scheme width degree 3 w) n x y) :
    equation (scheme width degree 2 w) n x (fun i => -y i) := by
  intro h d rest cut
  have z:=congrArg (List.map flip) cut
  rw [rowNeg,List.map_append,twice,List.map_replicate] at z
  have zero : flip (0,0)=(0,0) := by decide
  rw [zero,List.map_append,List.map_reverse,List.map_cons] at z
  have value:=he (h.map flip) (flip d) (rest.map flip) z
  change signedCoeff (scheme width degree 2 w) h d%5=0
  rw [coeffFlip]; exact value

#print axioms equation_three_to_two
end RootSwapFive
