import LengthList

/-! Express the change from the ordinary label as a bounded search
over the joins. The designated variable for digit j is 3j. -/
namespace ThreeRows.Bounded.Tableau
open Bits Stamps Pins Encoding Columns Cuts

variable {t l : Nat} {w : Word} {x : Nat}

def flipped (w : Word) (x : Nat) :=
  x/10 % 3 = 0 ∧ x/10/3 < w.size ∧
  ((x%10 = 1 ∧ digit w (x/10/3) = 1) ∨ x%10 = 3 ∨
    (x%10 = 5 ∧ digit w (x/10/3) = 0))

theorem flip_at (w : Word) (i : Fin t) (k : Nat) (h : k < 10) :
    (eastward (t := t) (sites w) (V i k) ≠ east t (V i k)) ↔ flipped w (V i k) := by
  have eq : V i k/10 = i.val := by unfold V; omega
  unfold flipped
  rw [eq,Switch.vmod i h]
  by_cases test : i.val%3 = 0 ∧ i.val/3 < w.size
  · have p := at_site w i (⟨i.val/3,test.2⟩) (by dsimp; omega)
    dsimp only at p
    rw [Bits.in_range test.2]
    by_cases range : k = 1 ∨ k = 3 ∨ k = 5
    · rw [pinned p (by omega),Switch.east_v i (by omega)]
      have decidePin : ∀ k : Nat, k = 1 ∨ k = 3 ∨ k = 5 → ∀ b : Bool,
          pin b k ≠ sign 2 k ↔
          ((k = 1 ∧ b.toNat = 1) ∨ k = 3 ∨ (k = 5 ∧ b.toNat = 0)) := by
        intro j hj
        rcases hj with rfl|rfl|rfl <;> decide
      simp only [test.1,test.2,true_and]
      exact decidePin k range _
    · have same : eastward (t := t) (sites w) (V i k) = east t (V i k) := by
        simp only [eastward,at_stamp _ i h,p,Switch.vmod i h,alter]
        split <;> first | omega | skip
        split <;> first | omega | skip
        split <;> first | omega | rfl
      rw [same]
      simp only [ne_eq,not_true_eq_false,false_iff]
      omega
  · have off : sites w i = none := by
      unfold sites
      split
      · exact Array.getElem?_eq_none (by omega)
      · rfl
    rw [unpinned off h]
    simp only [ne_eq,not_true_eq_false,false_iff]
    omega

theorem flip (width : 3*w.size ≤ t) (x : Nat) :
    (eastward (t := t) (sites w) x ≠ east t x) ↔ flipped w x := by
  by_cases inside : x < 10*t
  · let i : Fin t := ⟨x/10,by omega⟩
    have eq : V i (x%10) = x := Nat.div_add_mod _ _
    have c := flip_at w i (x%10) (by omega)
    rwa [eq] at c
  · rw [outside _ (by omega)]
    simp [flipped,show ¬ x/10/3 < w.size by omega]

def changeAt (f : Formula t l) (w : Word) (c : Nat) :=
  ∃ i, i < (program f).p ∧ (i+1 < (program f).p ∧
    c+1 = before (program f) (i+1) ∧ flipped w i)

theorem label_change (f : Formula t l) (width : 3*w.size ≤ t)
    (r : Fin 3) (c : Fin (ncols f-1)) :
    (sheet f (sites w)).verticalMountain (r,c) ≠ (reduce f).verticalMountain (r,c) ↔
      changeAt f w c.val := by
  have left (i) (hi : i+1 < (program f).p) (e : c.val+1 = before (program f) (i+1)) :
      (sheet f (sites w)).verticalMountain (r,c) ≠ (reduce f).verticalMountain (r,c) ↔
      flipped w i := by
    rw [← flip width]
    unfold sheet reduce
    rw [label_at (p := layout f (sites w)) hi r c e,label_at hi r c e]
    change ((i%2 == 0) == eastward (t := t) (sites w) i) ≠ ((i%2 == 0) == east t i) ↔ _
    cases (i%2 == 0) <;> cases eastward (t := t) (sites w) i <;>
      cases east t i <;> decide
  constructor
  · intro h
    have bound : c.val+1 < columns (program f) := by
      have e : c.val < columns (program f)-1 := c.isLt
      omega
    rcases edge_location (program f) r.val bound with same|⟨i,hi,e⟩
    · exact False.elim (h (same_pass _ (eastward (t := t) (sites w)) _ _ same))
    · exact ⟨i,by omega,hi,e,(left i hi e).mp h⟩
  · rintro ⟨i,_,hi,e,d⟩
    exact (left i hi e).mpr d

theorem east_change (f : Formula t l) (width : 3*w.size ≤ t) (r c : Nat) :
    Physical.eastBit (sheet f (sites w)) r c = true ↔
    ((Physical.eastBit (reduce f) r c = true) ↔
      ¬ (r < 3 ∧ c < ncols f-1 ∧ changeAt f w c)) := by
  by_cases b : r < 3 ∧ c < ncols f-1
  · have same := label_change f width ⟨r,b.1⟩ ⟨c,b.2⟩
    dsimp only at same
    rw [← same]
    have b' : r < 3 ∧ c < columns (program f)-1 := b
    simp only [Physical.eastBit,dif_pos b,dif_pos b']
    simp only [b.1,b.2,true_and]
    cases (sheet f (sites w)).verticalMountain (⟨r,b.1⟩,⟨c,b.2⟩) <;>
      cases (reduce f).verticalMountain (⟨r,b.1⟩,⟨c,b.2⟩) <;> decide
  · have b' : ¬ (r < 3 ∧ c < columns (program f)-1) := b
    have no : ¬ (r < 3 ∧ c < ncols f-1 ∧ changeAt f w c) := fun e => b ⟨e.1,e.2.1⟩
    simp only [Physical.eastBit,dif_neg b,dif_neg b']
    simp [no]

end ThreeRows.Bounded.Tableau
