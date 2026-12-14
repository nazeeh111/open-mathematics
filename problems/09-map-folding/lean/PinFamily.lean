import PinPrinter
import MachineTransducer
import GridParity

/-! Exact support on physical creases. The two cuts for each input
digit are specified without reference to the values of any bits. -/
namespace ThreeRows.Bounded.Tableau
open Bits Source Pins Stamps TapeMachine

variable {n t l : Nat} {w z : Word}

def index (h : 3*n ≤ t) (j : Fin n) : Fin t := ⟨3*j.val,by omega⟩

theorem site (h : 3*n ≤ t) (hw : w.size = n) (j : Fin n) :
    sites w (index h j) = some (w[j.val]?.getD false) := by
  have hi : j.val < w.size := by omega
  rw [Array.getElem?_eq_getElem hi]
  exact at_site w _ ⟨j.val,hi⟩ rfl

theorem same_sites (t : Nat) (hw : w.size = n) (hz : z.size = n) :
    SameSites (sites (t := t) w) (sites z) := by
  intro i
  unfold sites
  by_cases e : i.val/3 < n
  · have a : i.val/3 < w.size := by omega
    have b : i.val/3 < z.size := by omega
    rw [Array.getElem?_eq_getElem a,Array.getElem?_eq_getElem b]
    split <;> rfl
  · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]

theorem index_of_change (h : 3*n ≤ t) (hw : w.size = n) (hz : z.size = n) (i : Fin t)
    (diff : sites w i ≠ sites z i) :
    ∃ j : Fin n, i = index h j ∧ w[j.val]? ≠ z[j.val]? := by
  unfold sites at diff
  split at diff
  · rename_i e
    have small : i.val/3 < n := by
      by_cases good : i.val/3 < n
      · exact good
      apply False.elim
      apply diff
      rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
    exact ⟨⟨i.val/3,small⟩,Fin.ext (by dsimp [index]; omega),diff⟩
  · contradiction

/-- A constant background with exactly three positive and three
negative occurrences of every input coordinate. Horizontally
adjacent cells have a vertical crease in the physical grid. -/
structure Pairs (n d : Nat) (g : Word → MapFolding.Assignment d)
    (a b : Fin n → Nat) : Prop where
  places : ∀ i, a i < b i ∧ b i < d-1 ∧ a i % 2 = 1 ∧ b i % 2 = 1
  order : ∀ i j, i.val < j.val → b i < a j
  admissible : ∀ w : Word, w.size = n → CutMinimum.Admissible (g w)
  seams : ∀ w z : Word, w.size = n → z.size = n →
    (g w).horizontalMountain = (g z).horizontalMountain
  signs : ∀ w : Word, w.size = n → ∀ i r,
    let p := places i
    (g w).verticalMountain (r,⟨a i,Nat.lt_trans p.1 p.2.1⟩) = !(w[i.val]?.getD false) ∧
    (g w).verticalMountain (r,⟨b i,p.2.1⟩) = w[i.val]?.getD false
  support : ∀ w z : Word, w.size = n → z.size = n → ∀ r c,
    (g w).verticalMountain (r,c) ≠ (g z).verticalMountain (r,c) ↔
      ∃ i, w[i.val]? ≠ z[i.val]? ∧ (c.val = a i ∨ c.val = b i)

theorem pinned_sites (f : Formula t l) (h : 3*n ≤ t) :
    Pairs n (ncols f) (fun w => sheet f (sites w))
      (fun i => first f (index h i)) (fun i => second f (index h i)) := by
  refine ⟨fun i => two_cuts f (index h i),?_,?_,?_,?_,?_⟩
  · intro i j e
    exact Pins.disjoint f (i := index h i) (j := index h j) (by dsimp [index]; omega)
  · intro w _
    exact BlockParity.admissible (layout f (sites w))
  · intro w z _ _
    exact (fixed_seams _ _).trans (fixed_seams _ _).symm
  · intro w hw i r
    exact Pins.labels _ _ _ (site h hw i) r
  · intro w z hw hz r c
    rw [affected _ _ _ (same_sites _ hw hz)]
    constructor
    · rintro ⟨i,ne,whereAt⟩
      obtain ⟨j,rfl,a⟩ := index_of_change h hw hz i ne
      exact ⟨j,a,whereAt⟩
    · rintro ⟨i,ne,whereAt⟩
      refine ⟨index h i,?_,whereAt⟩
      rw [site h hw,site h hz]
      have a : i.val < w.size := by omega
      have b : i.val < z.size := by omega
      rw [Array.getElem?_eq_getElem a,Array.getElem?_eq_getElem b] at ne ⊢
      exact ne

/-- A single deterministic machine prints all lengths. At every
length the word is an exact projection with the stated support.
The equivalence uses the unrestricted order on physical cells. -/
theorem six_occurrences {L : Word → Prop} (h : Nondeterministic L) :
    ∃ u : Word → Word, Prints u ∧
      (∀ w, L w ↔ foldable (u w)) ∧
      ∀ n, ∃ (d : Nat) (g : Word → MapFolding.Assignment d) (a b : Fin n → Nat),
        0 < d ∧ Pairs n d g a b ∧ ∀ w : Word, w.size = n →
          Bits.labels (u w) = Physical.serialize (g w) ∧
          (L w ↔ ∃ o, MapFolding.ValidStack (g w) o) := by
  obtain ⟨s,spec⟩ := length_lists h
  obtain ⟨p,print⟩ := spec.printer
  have eq (w : Word) : emitted p w = mapWord (wordFor s w) := congrArg mapWord (print w)
  refine ⟨emitted p,printer_machine p,?_,?_⟩
  · intro w
    rw [eq]
    exact (spec.iff w).trans (fold_word _ _)
  · intro n
    have room := Nat.mul_le_mul_left 3 (spec.length n)
    refine ⟨_,_,_,_,positive_width _,pinned_sites (rename (s n)) room,?_⟩
    intro w hw
    subst n
    constructor
    · rw [eq,wordFor]
      exact as_labels (Physical.binary _)
    · exact (spec.iff w).trans (stack _ _)

end ThreeRows.Bounded.Tableau
