import CellEnds
import CellAxis

/-!
Convert the partition count to two ordinary bits plus the dummy count.
When the virtual-line data of a probe are supplied by such a partition
this proves the count check consumed by the compiler.
-/
namespace PalletLoading.Cells
variable {a b x p q W : ℕ} {s : List Piece} {e : Piece}

def Piece.test (e : Piece) (a b x : ℕ) (kind extra : Bool) : Bool :=
  (e.kind == kind) && (e.extra == extra) &&
    (e.start % other a b e.kind == x % other a b e.kind)

def seen (a b x : ℕ) (kind extra : Bool) (s : List Piece) : Bool :=
  s.any (fun e => e.test a b x kind extra)

theorem seen_iff (a b x : ℕ) (t d : Bool) (s : List Piece) :
    seen a b x t d s = true ↔
      ∃ e ∈ s, e.kind = t ∧ e.extra = d ∧ e.matches a b x := by
  simp [seen,Piece.test,Piece.matches,and_assoc]

theorem seen_add (cop : a.Coprime b) (bound : q < a*b)
    (tail : Line a b (e.start + width a b e.kind) q s) (x : ℕ) (t d : Bool) :
    (seen a b x t d (e::s)).toNat =
      (e.test a b x t d).toNat + (seen a b x t d s).toNat := by
  have split : seen a b x t d (e::s) = (e.test a b x t d || seen a b x t d s) := by
    simp [seen]
  rw [split]
  cases ht : e.test a b x t d <;> cases h : seen a b x t d s <;> try rfl
  obtain ⟨f,hf,hk,_,hm⟩ := (seen_iff _ _ _ _ _ _).mp h
  simp only [Piece.test,Bool.and_eq_true,beq_iff_eq] at ht
  unfold Piece.matches at hm
  rw [hk,←ht.1.1] at hm
  exact False.elim (Line.separate cop bound tail hf (ht.2.trans hm.symm))

def countFour (a b x : ℕ) (s : List Piece) : ℕ :=
  (seen a b x false false s).toNat + (seen a b x true false s).toNat +
    ((seen a b x false true s).toNat + (seen a b x true true s).toNat)

theorem Line.matches_eq (cop : a.Coprime b) (bound : q < a*b)
    (line : Line a b p q s) (x : ℕ) :
    numMatches a b x s = (countFour a b x s : ℤ) := by
  induction line with
  | nil => rfl
  | cons e tail ih =>
    have old := ih bound
    rw [numMatches,old]
    simp only [countFour,seen_add cop bound tail x]
    by_cases hm : e.start % other a b e.kind = x % other a b e.kind
    · rw [if_pos hm]
      simp only [Piece.test,hm,beq_self_eq_true,Bool.and_true]
      cases e.kind <;> cases e.extra <;> simp <;> omega
    · rw [if_neg hm]
      have off : (e.start % other a b e.kind == x % other a b e.kind) = false :=
        beq_eq_false_iff_ne.mpr hm
      simp [Piece.test,off]

theorem Line.bits (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (bound : W < a*b)
    (deep : x+a+b ≤ W) (line : Line a b p q s) (fit : q ≤ W)
    (left : p ≤ b) (right : W ≤ q+b) :
    (countFour a b x s : ℤ) = reach a b x p + reach a b (W-a-b-x) (W-q) := by
  rw [←line.matches_eq cop (fit.trans_lt bound)]
  exact line.two_ends pa pb cop bound deep fit left right

theorem Axis.count_of_line {ι : Type*} {z : Assignment ι} {r : Axis ι}
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (bound : W < a*b)
    (deep : x+a+b ≤ W) (line : Line a b p q s) (fit : q ≤ W)
    (left : p ≤ b) (right : W ≤ q+b)
    (ordinary : ∀ t, r.slot t z = seen a b x t false s)
    (extra : ∀ t, r.dummy t = seen a b x t true s)
    (near : (r.value z false : ℤ) = reach a b x p)
    (far : (r.value z true : ℤ) = reach a b (W-a-b-x) (W-q)) :
    (r.slot false z).toNat + (r.slot true z).toNat + r.charge =
      r.value z false + r.value z true := by
  have e := line.bits pa pb cop bound deep fit left right
  rw [←near,←far] at e
  simp only [Axis.charge,ordinary,extra]
  unfold countFour at e
  omega

end PalletLoading.Cells
