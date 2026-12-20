import Std

namespace Quartic.Transfer

/-- The q fixed zeros are the ordinary edges leaving the cyclic component.
    The other two counts are the remaining incidences of each switched bit
    at the same outside vertex. -/
structure Cell where
  fixed : Nat
  zero : Nat
  one : Nat

def Cell.pairs (v : Cell) := min (v.fixed + v.zero) v.one

def Cell.size (v : Cell) := v.fixed + v.zero + v.one

def total (f : Cell → Nat) (xs : List Cell) := (xs.map f).sum

theorem fixedBound (xs : List Cell) :
    total Cell.fixed xs + total Cell.pairs xs ≤ total Cell.size xs := by
  induction xs with
  | nil => simp [total]
  | cons v vs ih =>
    have hm : v.pairs ≤ v.one := Nat.min_le_right ..
    simp only [total, List.map_cons, List.sum_cons, Cell.size] at ih ⊢
    omega

theorem allPaired (xs : List Cell)
    (full : total Cell.size xs = total Cell.fixed xs + total Cell.pairs xs) :
    ∀ v ∈ xs, v.zero = 0 ∧ v.one ≤ v.fixed := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ht := fixedBound as
    have hm : a.pairs ≤ a.one := Nat.min_le_right ..
    have hn : a.pairs ≤ a.fixed + a.zero := Nat.min_le_left ..
    simp only [total, List.map_cons, List.sum_cons, Cell.size] at full ht
    have rest : total Cell.size as = total Cell.fixed as + total Cell.pairs as := by
      simp only [total]
      omega
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · omega
    · exact ih rest v h

theorem signedGain (xs : List Cell)
    (five : total Cell.fixed xs = 5)
    (gain : total Cell.size xs < 6 + total Cell.pairs xs) :
    ∀ v ∈ xs, v.zero = 0 ∧ v.one ≤ v.fixed := by
  have := fixedBound xs
  exact allPaired xs (by omega)

theorem noGain (xs : List Cell)
    (six : 6 ≤ total Cell.fixed xs) :
    6 + total Cell.pairs xs ≤ total Cell.size xs := by
  have := fixedBound xs
  omega

theorem doubledVisit (b b' : Nat) (six : b = 6)
    (adjoin : b'+8 = b+4) (cut : 4 ≤ b') : False := by omega

theorem treeSide (n p t outside debt : Nat)
    (nonempty : 1 ≤ n)
    (degree : 2*n+2 = p+t+outside)
    (contacts : p ≤ n+debt)
    (one : debt ≤ 1)
    (noOtherEdges : outside = 0) :
    n+1 ≤ t ∧ (t ≤ 2 → n = 1) := by omega

theorem noPureForest (n c t b : Nat)
    (forest : n+2*c ≤ t+1)
    (positive : 1 ≤ c) (sub : t ≤ b) (bound : b ≤ 10) :
    n ≤ 9 := by omega

theorem afterForest (n b : Nat) (lower : 4 ≤ n)
    (budget : b ≤ 10)
    (shape : b = 2*n+2 ∨ (b = 2*n ∧ 8 ≤ n)) :
    n = 4 ∧ b = 10 := by omega

/-- Each used connected piece of the small side costs at least
    two exits and one containing contacts costs three beyond them. -/
structure Piece where
  ports : Nat
  exits : Nat
  small : 2 ≤ exits
  extra : 0 < ports → ports+3 ≤ exits

def count (f : Piece → Nat) (xs : List Piece) := (xs.map f).sum

theorem manyPieces (xs : List Piece) :
    count Piece.ports xs + 2*xs.length ≤ count Piece.exits xs ∧
    (0 < count Piece.ports xs →
       count Piece.ports xs + 2*xs.length + 1 ≤ count Piece.exits xs) := by
  induction xs with
  | nil => simp [count]
  | cons p ps ih =>
    have hs := p.small
    have he := p.extra
    simp only [count, List.map_cons, List.length_cons, List.sum_cons] at ih ⊢
    omega

theorem components (xs : List Piece) (q : Nat)
    (hit : 0 < count Piece.ports xs)
    (sub : count Piece.exits xs ≤ q) (bound : q ≤ 6)
    (parity : (count Piece.ports xs + q) % 2 = 0) :
    xs.length = 1 ∧ q = count Piece.ports xs + 4 ∧
    q ≤ count Piece.exits xs + 1 ∧ (q = 5 ∨ q = 6) := by
  have ne : 1 ≤ xs.length := by
    cases xs with
    | nil => simp [count] at hit
    | cons => simp
  have := (manyPieces xs).2 hit
  omega

theorem newEdge (p q x : Nat)
    (port : q = p+4) (budget : q ≤ 6) (size : x+1 ≤ p+q) :
    x ≤ 7 ∧ (q = 5 → x ≤ 5) := by omega

theorem matchedExit (ordinary outside near : Nat) (many : 2 ≤ ordinary)
    (split : ordinary = outside + near) (rare : outside ≤ 1) :
    1 ≤ near := by omega

theorem closingCycle (p u bridge length : Nat)
    (one : p ≤ 4) (two : u ≤ 4) (lift : bridge ≤ 3)
    (walk : length = p + 2 + u + bridge) (girth : 16 ≤ length) :
    False := by omega

theorem retainedMark (l p q marks : Nat)
    (girth : 16 ≤ l)
    (edges : l ≤ marks+2)
    (lost : p ≤ 10 ∧ q ≤ 10)
    (shorter : l < 24 → p ≤ 7 ∧ q ≤ 7 ∧ marks = l) :
    p+q < marks := by
  by_cases h : l < 24
  · have := shorter h
    omega
  · omega

end Quartic.Transfer
