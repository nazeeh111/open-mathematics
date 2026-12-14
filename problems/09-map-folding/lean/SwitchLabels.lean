import TurnLabels
import SwitchDecode

/-!
Each setting bit exchanges two homogeneous cuts. The cuts are disjoint,
all other labels are constant, and every transverse crease is fixed.
-/
namespace ThreeRows.Switch
open Stamps Encoding Transmission Cuts
open Columns (columns before assignment)

variable {t l : Nat} {f : Formula t l} {s u : Fin t → Bool}
    {i j : Fin t} {x : Nat}

def sheet (f : Formula t l) (s : Fin t → Bool) :
    MapFolding.Assignment (columns (program f)) :=
  assignment (programWith f s)

theorem fixed_seams (f : Formula t l) (s : Fin t → Bool) :
    (sheet f s).horizontalMountain = (assignment (program f)).horizontalMountain :=
  south_fixed _ (direction s)

theorem different (s u : Fin t → Bool) (x : Nat) :
    direction s x ≠ direction u x ↔
      ∃ i, s i ≠ u i ∧ (x = V i 6 ∨ x = V i 7) := by
  constructor
  · intro h
    have b : x%10 = 6 ∨ x%10 = 7 := by
      by_cases d : x%10 ≠ 6 ∧ x%10 ≠ 7
      · exact False.elim (h ((ordinary s x (.inl d)).trans (ordinary u x (.inl d)).symm))
      omega
    have top : x < 10*t := by
      by_cases d : 10*t ≤ x
      · exact False.elim (h ((ordinary s x (.inr d)).trans (ordinary u x (.inr d)).symm))
      omega
    let i : Fin t := ⟨x/10,by omega⟩
    have eq : x = V i (x%10) := by change x = 10*(x/10)+x%10; omega
    refine ⟨i,?_,by rcases b with b|b <;> rw [b] at eq <;> simp [eq]⟩
    rw [eq,toggled s i b,toggled u i b] at h
    exact fun e => h (congrArg Bool.not e)
  · rintro ⟨i,ne,rfl|rfl⟩
    · rw [toggled s i (by decide),toggled u i (by decide)]
      simpa using ne
    · rw [toggled s i (by decide),toggled u i (by decide)]
      simpa using ne

theorem position {i : Fin t} (l : Nat) {k} (h : k < 9) :
    V i k + 1 < total t l := by unfold V total; omega

def first (f : Formula t l) (i : Fin t) := cut (program f) (V i 6)
def second (f : Formula t l) (i : Fin t) := cut (program f) (V i 7)

theorem two_cuts (f : Formula t l) (i : Fin t) :
    first f i < second f i ∧ second f i < columns (program f)-1 ∧
    first f i % 2 = 1 ∧ second f i % 2 = 1 :=
  ⟨increasing (program f) (i := V i 6) (j := V i 7) (by unfold V; omega),
    (exists_cut (program f) (position (i := i) l (k := 7) (by decide))).1,
    (exists_cut (program f) (position (i := i) l (k := 6) (by decide))).2.1,
    (exists_cut (program f) (position (i := i) l (k := 7) (by decide))).2.1⟩

theorem disjoint (f : Formula t l) (h : i.val < j.val) :
    second f i < first f j := increasing (program f) (i := V i 7) (j := V j 6) (by unfold V; omega)

theorem labels (f : Formula t l) (s : Fin t → Bool) (i : Fin t) (r : Fin 3) :
    let b := two_cuts f i
    (sheet f s).verticalMountain (r,⟨first f i,Nat.lt_trans b.1 b.2.1⟩) = (!s i) ∧
    (sheet f s).verticalMountain (r,⟨second f i,b.2.1⟩) = s i := by
  dsimp only [sheet]
  have lft : V i 6+1 < (programWith f s).p := position l (by decide)
  have rgt : V i 7+1 < (programWith f s).p := position l (by decide)
  rw [label_at lft _ _ (exists_cut _ lft).2.2,label_at rgt _ _ (exists_cut _ rgt).2.2]
  change (((V i 6 % 2 == 0) == direction s (V i 6)) = (!s i)) ∧
    (((V i 7 % 2 == 0) == direction s (V i 7)) = s i)
  rw [toggled _ _ (by decide),toggled _ _ (by decide),
    show V i 6 % 2 = 0 by unfold V; omega, show V i 7 % 2 = 1 by unfold V; omega]
  cases s i <;> decide

theorem affected (f : Formula t l) (s u : Fin t → Bool) (r : Fin 3)
    (c : Fin (columns (program f)-1)) :
    (sheet f s).verticalMountain (r,c) ≠ (sheet f u).verticalMountain (r,c) ↔
      ∃ i, s i ≠ u i ∧ (c.val = first f i ∨ c.val = second f i) := by
  constructor
  · intro changeBit
    have bound : c.val+1 < columns (program f) := by omega
    rcases edge_location _ r.val bound with same|⟨x,hi,e⟩
    · exact False.elim (changeBit ((same_pass _ (direction s) r c same).trans
        (same_pass _ (direction u) r c same).symm))
    have diff : direction s x ≠ direction u x := by
      intro eq
      apply changeBit
      exact (label_at (p := programWith f s) hi r c e).trans
        ((congrArg (fun b => (x%2 == 0) == b) eq).trans
          (label_at (p := programWith f u) hi r c e).symm)
    obtain ⟨i,ne,h|h⟩ := (different s u x).mp diff
    · subst x
      exact ⟨i,ne,.inl (by unfold first cut; omega)⟩
    · subst x
      exact ⟨i,ne,.inr (by unfold second cut; omega)⟩
  · rintro ⟨i,ne,h|h⟩
    · have eq : c = ⟨first f i,Nat.lt_trans (two_cuts f i).1 (two_cuts f i).2.1⟩ :=
        Fin.ext h
      rw [eq,(labels f s i r).1,(labels f u i r).1]
      simpa using ne
    · have eq : c = ⟨second f i,(two_cuts f i).2.1⟩ := Fin.ext h
      rw [eq,(labels f s i r).2,(labels f u i r).2]
      exact ne

end ThreeRows.Switch
