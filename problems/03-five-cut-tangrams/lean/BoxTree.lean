import Rectangles
import MaskIndexRepeat

namespace Tangrams.Boxes
open Upper Greedy

inductive Tree where
  | leaf (box : Box)
  | residual (s n : Nat)
  | splitStart (atValue : Nat) (left right : Tree)
  | splitEnd (atValue : Nat) (left right : Tree)

def Tree.covers : Tree → Nat → Nat → Bool
  | .leaf box, s, n => box.contains s n
  | .residual s' n', s, n => s == s' && n == n'
  | .splitStart v l r, s, n => if s < v then l.covers s n else r.covers s n
  | .splitEnd v l r, s, n => if s+n < v then l.covers s n else r.covers s n

def verify (probe : Box → Nat → Nat → Bool) (special : Nat → Nat → Bool) : Tree → Bool
  | .leaf box => decide (box.hi ≤ 512) && test (probe box) box.e 10 box.p box.hints
  | .residual s n => special s n
  | .splitStart _ l r | .splitEnd _ l r => verify probe special l && verify probe special r

abbrev Join (code : α → Nat → Nat) (a b : α) := ReadWindow code a b 0

theorem in_larger_range {α : Type} {word : Nat → α} {s n i k : Nat} {box : Box}
    (inside : box.contains s n = true) (mate : HasMate word s n i k) :
    HasMate word box.lo (box.hi-box.lo) (s+i-box.lo) k := by
  simp only [Box.contains, Bool.and_eq_true, decide_eq_true_eq] at inside
  obtain ⟨⟨⟨lo, _⟩, _⟩, hi⟩ := inside
  obtain ⟨positive, fit, q, qfit, order, equal⟩ := mate
  refine ⟨positive, by omega, s+q-box.lo, by omega, ?_, ?_⟩
  · rcases order with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · simpa only [show box.lo+(s+i-box.lo)=s+i by omega,
      show box.lo+(s+q-box.lo)=s+q by omega] using equal

theorem tree_reject {word : Nat → α} {s n : Nat} {t : Tree}
    {probe : Box → Nat → Nat → Bool} {special : Nat → Nat → Bool}
    (valid : verify probe special t = true)
    (coverage : t.covers s n = true)
    (found : ∀ box, box.hi ≤ 512 → box.contains s n = true →
      ∀ i k, HasMate word s n i k → k ≤ 16 → probe box (s+i) k = true)
    (exceptional : special s n = true → ¬ PairedFactor word s n) :
    ¬ PairedFactor word s n := by
  induction t with
  | leaf box =>
    obtain ⟨limit, checked⟩ := Bool.and_eq_true_iff.mp valid
    exact rejects coverage (found box (of_decide_eq_true limit) coverage) checked
  | residual p len =>
    obtain ⟨hp, hl⟩ := Bool.and_eq_true_iff.mp coverage
    exact exceptional (by simpa [beq_iff_eq.mp hp, beq_iff_eq.mp hl] using valid)
  | splitStart v l r hl hr =>
    obtain ⟨vl, vr⟩ := Bool.and_eq_true_iff.mp valid
    by_cases c : s < v
    · exact hl vl (by simpa [Tree.covers, c] using coverage)
    · exact hr vr (by simpa [Tree.covers, c] using coverage)
  | splitEnd v l r hl hr =>
    obtain ⟨vl, vr⟩ := Bool.and_eq_true_iff.mp valid
    by_cases c : s+n < v
    · exact hl vl (by simpa [Tree.covers, c] using coverage)
    · exact hr vr (by simpa [Tree.covers, c] using coverage)

def probe (rows : α → Nat) (index : α → Nat → Nat → Nat) (a b : α)
    (box : Box) (cursor k : Nat) : Bool :=
  MaskIndex.possible rows index a b box.lo (box.hi-box.lo) (cursor-box.lo) k

theorem probe_catches {α : Type} {rows : α → Nat} {index : α → Nat → Nat → Nat}
    {code : α → Nat → Nat} {decode : Nat → Nat}
    (rowFit : MaskIndex.RowsFit rows) (digits : MaskIndex.DigitsSound rows code)
    (indexValid : MaskIndex.IndexSound rows index) (buckets : RepeatFilter.PhaseBuckets code decode)
    (a b : α) (distinct : a ≠ b) {s n : Nat} (limit : n ≤ 180) :
    ∀ box, box.hi ≤ 512 → box.contains s n = true →
    ∀ i k, HasMate (Join code a b) s n i k → k ≤ 16 →
      probe rows index a b box (s+i) k = true := by
  intro box hi inside i k mate _
  have bounds := inside
  simp only [Box.contains, Bool.and_eq_true, decide_eq_true_eq] at bounds
  have small := MaskIndex.mate_size_le_eleven buckets a b distinct (by omega : s+n ≤ 512) limit mate
  exact MaskIndex.possible_sound rowFit digits indexValid a b
    (by omega) (fun _ => small) (in_larger_range inside mate)

end Tangrams.Boxes
