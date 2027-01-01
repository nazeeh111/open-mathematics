import Mathlib.Data.Nat.Find
import CellMonotone
import CellPeriods

/-!
The first true probe reconstructs the coordinate of a present slot.
Here m is the modulus, n the extent of the tile along the probed
axis, H the length of the window, and r the slot residue.
-/
namespace PalletLoading.Cells
variable {ι : Type*} {m n H r p q : ℕ} {z : Assignment ι}

def Progression (m n H r : ℕ) (g : ℕ → Gate ι) (z : Assignment ι) : Prop :=
  ∀ p < H, p % m = r →
    (H < p+m+n → (g p).on z) ∧ (p+m < H → Step (g p) (g (p+m)) z)

def OriginAt (m n H r : ℕ) (g : ℕ → Gate ι) (z : Assignment ι) (u : ℕ) : Prop :=
  u+n ≤ H ∧ u % m = r ∧ ∀ p < H, p % m = r → ((g p).on z ↔ u ≤ p)

theorem binary_progression (m n H r : ℕ) (g : ℕ → Gate ι) :
    Binary (Progression m n H r g) := by
  intro z h p hp hr
  constructor
  · intro endpt
    exact binary_of_pair (g p).left (g p).right (g p).test z
      (h.weaken fun _ w => (w p hp hr).1 endpt)
  · intro later
    exact binary_step (g p) (g (p+m)) z (h.weaken fun _ w => (w p hp hr).2 later)

theorem Progression.later {g : ℕ → Gate ι} (h : Progression m n H r g z)
    (hp : p % m = r) (hq : q % m = r) (inside : q < H)
    (old : (g p).on z) (le : p ≤ q) : (g q).on z := by
  obtain ⟨k,rfl⟩ := (hits_iff m q p).mp ⟨le,hp.trans hq.symm⟩
  clear hq le
  induction k with
  | zero => simpa using old
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at inside ⊢
    have small : p+m*k < H := by omega
    have res : (p+m*k)%m = r := by simpa using hp
    exact (h _ small res).2 inside |>.2.2 (ih small)

theorem recover_origin (pos : 0 < m) (size : 0 < n)
    (low : r < m) (room : r+n ≤ H) {g : ℕ → Gate ι}
    (h : Progression m n H r g z) :
    ∃! u, OriginAt m n H r g z u := by
  classical
  let endpt := r + m*((H-n-r)/m)
  have div := Nat.mod_add_div (H-n-r) m
  have rem := Nat.mod_lt (H-n-r) pos
  have bound : endpt + n ≤ H := by unfold endpt; omega
  have residue : endpt % m = r := by simp [endpt,Nat.mod_eq_of_lt low]
  have active : (g endpt).on z :=
    (h endpt (by omega) residue).1 (by unfold endpt; omega)
  let OK (u : ℕ) := u+n ≤ H ∧ u%m = r ∧ (g u).on z
  have obtained : ∃ u, OK u := ⟨endpt,bound,residue,active⟩
  let u := Nat.find obtained
  obtain ⟨fit,res,atU⟩ := (show OK u from Nat.find_spec obtained)
  have exactBits (p : ℕ) (hp : p < H) (hr : p%m = r) :
      (g p).on z ↔ u ≤ p := by
    constructor
    · intro flag
      by_cases inside : p+n ≤ H
      · exact Nat.find_min' obtained ⟨inside,hr,flag⟩
      · omega
    · exact fun le => h.later res hr hp atU le
  refine ⟨u,⟨fit,res,exactBits⟩,?_⟩
  rintro v ⟨good,given,cover⟩
  exact Nat.le_antisymm ((cover u (by omega) res).mp atU)
    ((exactBits v (by omega) given).mp ((cover v (by omega) given).mpr le_rfl))

end PalletLoading.Cells
