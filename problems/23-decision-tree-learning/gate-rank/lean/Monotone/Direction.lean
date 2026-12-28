import Monotone.Slot
import Mathlib.Tactic.Linarith

/-! Minimize the two kinds of leaves separately. A partial problem describes
the inputs still possible after the simulated tests inside one child. -/
namespace CubeTree.Direction
open Tree Cone
variable {J : Type}

def count (b : Bool) : Tree J → ℕ
| .leaf z => if z = b then 1 else 0
| .ask _ l r => count b l + count b r

theorem both (t : Tree J) : count false t + count true t = t.leaves := by
  induction t with
  | leaf z => cases z <;> rfl
  | ask i l r ih ir =>
    simp only [count,leaves]
    omega

theorem live {t : Tree J} {b : Bool} {x : J → Bool} (h : t.eval x = b) :
    0 < count b t := by
  induction t with
  | leaf z =>
    change z = b at h
    simp [count,h]
  | ask j l r hl hr =>
    rw [count]
    rw [Tree.eval] at h
    split at h
    · have := hr h; omega
    · have := hl h; omega

def values (b : Bool) (P : Partial J) : Set ℕ :=
  {k | ∃ t : Tree J, agrees P t ∧ count b t = k}

noncomputable def price (b : Bool) (P : Partial J) := sInf (values b P)

theorem minimum (b : Bool) {P : Partial J} (h : Slot.fits P) :
    ∃ t : Tree J, agrees P t ∧ count b t = price b P := by
  obtain ⟨t, ok⟩ := h
  exact Nat.sInf_mem (show (values b P).Nonempty from ⟨_,t,ok,rfl⟩)

theorem lower (b : Bool) {P : Partial J} {t : Tree J} (h : agrees P t) :
    price b P ≤ count b t :=
  Nat.sInf_le (show count b t ∈ values b P from ⟨t,h,rfl⟩)

theorem positive {b : Bool} {P : Partial J} (h : Slot.fits P) :
    0 < price b P ↔ has P b := by
  constructor
  · intro p
    by_contra no
    have good : agrees P (.leaf (!b)) := by
      intro x a h
      have ne : a ≠ b := by rintro rfl; exact no ⟨x,h⟩
      cases a <;> cases b <;> simp_all [Tree.eval]
    have e := lower b good
    have z : count (J := J) b (.leaf (!b)) = 0 := by cases b <;> rfl
    omega
  · rintro ⟨x,hx⟩
    obtain ⟨t,ok,e⟩ := minimum b h
    rw [← e]
    exact live (ok x b hx)

theorem unit {P : Partial J} {b : Bool} (h : ∀ x a, P x a → a = b) :
    price b P ≤ 1 := by
  have good : agrees P (.leaf b) := fun x a hx => (h x a hx).symm
  simpa [count] using lower b good

theorem fix_le (b : Bool) {P : Partial J} (h : Slot.fits P) (j : J) (a : Bool) :
    price b (cut P j a) ≤ price b P := by
  obtain ⟨t,ok,e⟩ := minimum b h
  have good : agrees (cut P j a) t := fun x z hx => ok x z hx.1
  exact (lower b good).trans e.le

theorem split (b : Bool) {P : Partial J} (h : Slot.fits P) (j : J) :
    price b P ≤ price b (cut P j false) + price b (cut P j true) := by
  obtain ⟨l,hl,el⟩ := minimum b (Slot.restrict h j false).1
  obtain ⟨r,hr,er⟩ := minimum b (Slot.restrict h j true).1
  have ok : agrees P (.ask j l r) := by
    intro x a hx
    rw [Tree.eval]
    cases e : x j
    · exact hl x a ⟨hx,e⟩
    · exact hr x a ⟨hx,e⟩
  simpa only [count,el,er] using lower b ok

theorem budget {P : Partial J} {t : Tree J} (h : agrees P t) :
    4 * (price false P * price true P) ≤ t.leaves ^ 2 := by
  have first := lower false h
  have second := lower true h
  have sum := both t
  calc
    _ ≤ 4 * (count false t * count true t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul first second)
    _ ≤ _ := by
      rw [← sum]
      have aux (u v : ℕ) : 4 * (u * v) ≤ (u+v)^2 := by
        rcases le_total u v with hu|hv
        · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hu
          nlinarith
        · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hv
          nlinarith
      apply aux

end CubeTree.Direction
