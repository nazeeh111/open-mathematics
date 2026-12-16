import SwitchLabels
import PinnedWords

/-!
Each setting bit exchanges two homogeneous cuts. The cuts are disjoint,
all other labels are constant, and every transverse crease is fixed.
-/
namespace ThreeRows.Pins
open Stamps Encoding Transmission Cuts
open Columns (columns before assignment)

variable {t l : Nat} {f : Formula t l} {s u : Setting t}
    {i j : Fin t} {x : Nat}

def sheet (f : Formula t l) (s : Setting t) :
    MapFolding.Assignment (columns (program f)) :=
  assignment (layout f s)

theorem fixed_seams (f : Formula t l) (s : Setting t) :
    (sheet f s).horizontalMountain = (assignment (program f)).horizontalMountain :=
  south_fixed _ (eastward s)

def SameSites (s u : Setting t) := ∀ i, (s i).isSome = (u i).isSome

theorem different (e : SameSites s u) (x : Nat) (diff : eastward s x ≠ eastward u x) :
    ∃ i, s i ≠ u i ∧ (x = V i 1 ∨ x = V i 5) := by
  by_cases d : 10*t ≤ x
  · exact False.elim (diff ((outside s d).trans (outside u d).symm))
  let i : Fin t := ⟨x/10,by omega⟩
  have eq : x = V i (x%10) := by change x = 10*(x/10)+x%10; omega
  have same := e i
  unfold eastward at diff
  have h := at_stamp s i (k := x%10) (by omega)
  have k := at_stamp u i (k := x%10) (by omega)
  rw [← eq] at h k
  rw [h,k] at diff
  refine ⟨i,fun a => by rw [a] at diff; contradiction,?_⟩
  cases m : s i <;> cases n : u i <;> simp [m,n] at same diff
  by_cases j : x%10 = 1
  · rw [j] at eq; exact .inl eq
  by_cases l : x%10 = 5
  · rw [l] at eq; exact .inr eq
  simp [alter,j,l] at diff

theorem position {i : Fin t} (l : Nat) {k} (h : k < 9) :
    V i k + 1 < total t l := by unfold V total; omega

def first (f : Formula t l) (i : Fin t) := cut (program f) (V i 1)
def second (f : Formula t l) (i : Fin t) := cut (program f) (V i 5)

theorem two_cuts (f : Formula t l) (i : Fin t) :
    first f i < second f i ∧ second f i < columns (program f)-1 ∧
    first f i % 2 = 1 ∧ second f i % 2 = 1 :=
  ⟨increasing (program f) (i := V i 1) (j := V i 5) (by unfold V; omega),
    (exists_cut (program f) (position (i := i) l (k := 5) (by decide))).1,
    (exists_cut (program f) (position (i := i) l (k := 1) (by decide))).2.1,
    (exists_cut (program f) (position (i := i) l (k := 5) (by decide))).2.1⟩

theorem disjoint (f : Formula t l) (h : i.val < j.val) :
    second f i < first f j := increasing (program f) (i := V i 5) (j := V j 1) (by unfold V; omega)

theorem labels (f : Formula t l) (s : Setting t) (i : Fin t) {a : Bool} (p : s i = some a) (r : Fin 3) :
    let b := two_cuts f i
    (sheet f s).verticalMountain (r,⟨first f i,Nat.lt_trans b.1 b.2.1⟩) = (!a) ∧
    (sheet f s).verticalMountain (r,⟨second f i,b.2.1⟩) = a := by
  dsimp only [sheet]
  have lft : V i 1+1 < (layout f s).p := position l (by decide)
  have rgt : V i 5+1 < (layout f s).p := position l (by decide)
  rw [label_at lft _ _ (exists_cut _ lft).2.2,label_at rgt _ _ (exists_cut _ rgt).2.2]
  change (((V i 1 % 2 == 0) == eastward s (V i 1)) = (!a)) ∧
    (((V i 5 % 2 == 0) == eastward s (V i 5)) = a)
  rw [pinned p (by decide),pinned p (by decide),
    show V i 1 % 2 = 1 by unfold V; omega, show V i 5 % 2 = 1 by unfold V; omega]
  cases a <;> decide

theorem affected (f : Formula t l) (s u : Setting t) (sites : SameSites s u) (r : Fin 3)
    (c : Fin (columns (program f)-1)) :
    (sheet f s).verticalMountain (r,c) ≠ (sheet f u).verticalMountain (r,c) ↔
      ∃ i, s i ≠ u i ∧ (c.val = first f i ∨ c.val = second f i) := by
  constructor
  · intro changeBit
    have bound : c.val+1 < columns (program f) := by omega
    rcases edge_location _ r.val bound with same|⟨x,hi,e⟩
    · exact False.elim (changeBit ((same_pass _ (eastward s) r c same).trans
        (same_pass _ (eastward u) r c same).symm))
    have diff : eastward s x ≠ eastward u x := by
      intro eq
      apply changeBit
      exact (label_at (p := layout f s) hi r c e).trans
        ((congrArg (fun b => (x%2 == 0) == b) eq).trans
          (label_at (p := layout f u) hi r c e).symm)
    obtain ⟨i,ne,h|h⟩ := different sites x diff
    · subst x
      exact ⟨i,ne,.inl (by unfold first cut; omega)⟩
    · subst x
      exact ⟨i,ne,.inr (by unfold second cut; omega)⟩
  · rintro ⟨i,ne,pair⟩
    have same := sites i
    obtain ⟨a,d,hs,hu,neq⟩ : ∃ a d, s i = some a ∧ u i = some d ∧ a ≠ d := by
      cases m : s i <;> cases n : u i <;> simp_all
    rcases pair with h|h
    · have eq : c = ⟨first f i,Nat.lt_trans (two_cuts f i).1 (two_cuts f i).2.1⟩ :=
        Fin.ext h
      rw [eq,(labels f s i hs r).1,(labels f u i hu r).1]
      simpa using neq
    · have eq : c = ⟨second f i,(two_cuts f i).2.1⟩ := Fin.ext h
      rw [eq,(labels f s i hs r).2,(labels f u i hu r).2]
      exact neq

end ThreeRows.Pins
