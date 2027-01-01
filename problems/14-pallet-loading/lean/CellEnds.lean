import CellLine

/-!
The number of addressed entries, including dummies, is obtained
by one reachability test from each end. The proof applies to any
abstract interval partition below one period.
-/
namespace PalletLoading.Cells
variable {a b x p q u m W : ℕ} {e : Piece} {s : List Piece}

theorem reflect_residue (fit : p+u ≤ W) (deep : x+m+u ≤ W) :
    p % m = x % m ↔ (W-u-p) % m = (W-m-u-x) % m := by
  have g : (W-u-p) + p ≡ (W-m-u-x) + (x+m) [MOD m] := by
    rw [show W-u-p+p = W-u by omega,show W-m-u-x+(x+m) = W-u by omega]
  constructor
  · intro h
    have e : p ≡ x + m [MOD m] := by
      change p % m = (x+m) % m
      simpa using h
    exact e.add_right_cancel g
  · intro h
    have k : W-u-p ≡ W-m-u-x [MOD m] := h
    have e := k.add_left_cancel g
    change p % m = (x+m) % m at e
    simpa using e

theorem split_match (pos : 0 < m) (fit : p+u ≤ W) (deep : x+m+u ≤ W) :
    (if p % m = x % m then (1 : ℤ) else 0) =
    hit m x p + hit m (W-m-u-x) (W-u-p) := by
  unfold hit
  by_cases h : p % m = x % m
  · obtain ⟨e,f⟩ := reflect_pin pos fit deep h
    rw [if_pos h]
    split_ifs <;> omega
  · have h' := (reflect_residue fit deep).not.mp h
    simp [h,h']

def numMatches (a b x : ℕ) : List Piece → ℤ
  | [] => 0
  | e::s =>
    (if e.start % other a b e.kind = x % other a b e.kind then 1 else 0) +
      numMatches a b x s

theorem one_match {t : Bool} (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (bound : W < a*b)
    (deep : x+a+b ≤ W) (fit : p+width a b t ≤ W) :
    (if p % other a b t = x % other a b t then (1 : ℤ) else 0) =
    reach a b x p - reach a b x (p+width a b t) +
    (reach a b (W-a-b-x) (W-(p+width a b t)) -
     reach a b (W-a-b-x) (W-p)) := by
  have sm : x < a*b := by omega
  have sm' : W-a-b-x < a*b := by omega
  cases t with
  | false =>
    simp only [width,other,Bool.false_eq_true,if_false] at fit ⊢
    rw [split_match pa fit deep,reach_diff cop sm,
        ← show W-(p+b)+b = W-p by omega,reach_diff cop sm',
        show W-b-p = W-(p+b) by omega]
  | true =>
    have e : x+b+a ≤ W := by omega
    simp only [width,other,if_true] at fit ⊢
    rw [split_match pb fit e,reach_other cop sm,
        ← show W-(p+a)+a = W-p by omega,reach_other cop sm',
        show W-a-p = W-(p+a) by omega,show W-b-a-x = W-a-b-x by omega]

theorem Line.telescope (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (bound : W < a*b)
    (deep : x+a+b ≤ W) (line : Line a b p q s) (fit : q ≤ W) :
    numMatches a b x s =
    reach a b x p - reach a b x q +
    (reach a b (W-a-b-x) (W-q) - reach a b (W-a-b-x) (W-p)) := by
  induction line with
  | nil => simp [numMatches]
  | cons e tail ih =>
    rw [numMatches,one_match pa pb cop bound deep (le_trans tail.le fit),ih fit]
    omega

/-- Both end exclusions are at most b. The virtual line therefore
meets both probes used to count starts from the two directions. -/
theorem Line.two_ends (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (bound : W < a*b)
    (deep : x+a+b ≤ W) (line : Line a b p q s) (fit : q ≤ W)
    (left : p ≤ b) (right : W ≤ q+b) :
    numMatches a b x s = reach a b x p + reach a b (W-a-b-x) (W-q) := by
  have e := line.telescope pa pb cop bound deep fit
  rw [reach_zero a b (show x < q by omega),
    reach_zero a b (show W-a-b-x < W-p by omega)] at e
  omega

end PalletLoading.Cells
