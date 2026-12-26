import Direct.BudgetFixing
import Direct.BudgetWeight

/-! Outputs of disjoint blocks under raw pins. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I J : Type} [DecidableEq I] [DecidableEq J]

abbrev Family (I J : Type) := I → (J → Bool) → Bool

def labels (F : Family I J) (z : I × J → Bool) : I → Bool :=
  fun i => F i fun j => z (i,j)

def cut (F : Family I J) (i : I) (j : J) (b : Bool) : Family I J :=
  Function.update F i (pin (F i) j b)

def price (F : Family I J) : I → ℕ := fun i => best (F i) - 1
def live (F : Family I J) : I → Prop := fun i => 0 < best (F i)

variable (F : Family I J) (i : I) (j : J) (b : Bool)

theorem cut_self : cut F i j b i = pin (F i) j b := by
  simp [cut]

theorem cut_other {k : I} (ne : k ≠ i) : cut F i j b k = F k := by
  simp [cut, ne]

theorem cut_rep (a : ∀ k, Represented (F k)) :
    ∀ k, Represented (cut F i j b k) := by
  intro k
  by_cases p : k = i
  · subst k
    rw [cut_self]
    exact pin_rep (a i) j b
  rw [cut_other _ _ _ _ p]
  exact a k

theorem labels_pin (z : I × J → Bool) :
    labels (cut F i j b) z = labels F (Function.update z (i,j) b) := by
  funext k
  by_cases e : k = i
  · subst k
    simp only [labels, cut_self, pin]
    apply congrArg (F i)
    funext t
    by_cases h : t = j <;> simp [h, Function.update_apply]
  simp only [labels, cut_other _ _ _ _ e]
  apply congrArg (F k)
  funext t
  simp [Function.update_apply, e]

theorem labels_agree (z : I × J → Bool) {k : I} (ne : k ≠ i) :
    labels (cut F i j b) z k = labels F z k := by
  simp [labels, cut, ne]

theorem cut_live (a : ∀ k, Represented (F k)) :
    ∀ k, live (cut F i j b) k → live F k := by
  intro k h
  by_cases e : k = i
  · subst k
    unfold live at *
    by_contra! u
    obtain ⟨d,hd⟩ := best_zero (a i) (Nat.eq_zero_of_le_zero u)
    rw [cut_self] at h
    have v : best (pin (F i) j b) = 0 := zero_best d fun x => hd _
    omega
  simpa [live, cut, e] using h

omit [DecidableEq I] in
theorem Tree.read_agree (t : Tree I) {x y : I → Bool}
    (a : t.only fun k => x k = y k) : t.read x = t.read y := by
  induction t with
  | leaf => rfl
  | ask i l r p q =>
    rw [Tree.only] at a
    rw [Tree.read, Tree.read, a.1, p a.2.1, q a.2.2]

def Separates (F : Family I J) (law : (I → Bool) → Bool → Prop)
    (t : Tree (I × J)) :=
  ∀ z, law (labels F z) (t.read z)

def Strategy (F : Family I J) (law : (I → Bool) → Bool → Prop) (n : ℕ) :=
  ∃ t : Tree I, t.fresh ∧ t.only (live F) ∧ t.weight (price F) ≤ n ∧
    ∀ z, law (labels F z) (t.read (labels F z))

end Direct.Budget
