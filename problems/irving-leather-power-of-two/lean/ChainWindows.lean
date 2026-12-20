import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Monotone.Basic

/-! Chain windows in a finite partially ordered set. No assumptions on
the spacing of the selected events are used. -/
namespace IrvingLeather.ChainWindows
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [PartialOrder α] [Fintype α] (c : ℕ → α)

/-- The link for the interval from index a through index b. -/
def L (a b : ℕ) : Finset α :=
  univ.filter fun x => ¬c a ≤ x ∧ ¬x ≤ c b

@[simp] lemma mem {a b : ℕ} {x : α} : x ∈ L c a b ↔ ¬c a ≤ x ∧ ¬x ≤ c b := by
  simp [L]

variable (chain : Monotone c)

include chain in
theorem whole {a b : ℕ} (ab : a ≤ b) (x : α) :
    x ∈ L c a b ↔ ∀ i, a ≤ i → i ≤ b → ¬c i ≤ x ∧ ¬x ≤ c i := by
  rw [mem]
  exact ⟨fun ⟨u,v⟩ i lo hi => ⟨fun h => u ((chain lo).trans h),
    fun h => v (h.trans (chain hi))⟩,
    fun h => ⟨(h a le_rfl ab).1, (h b ab le_rfl).2⟩⟩

theorem convex {a b : ℕ} {x y z : α} (hx : x ∈ L c a b) (hz : z ∈ L c a b)
    (xy : x ≤ y) (yz : y ≤ z) : y ∈ L c a b := by
  rw [mem] at *
  exact ⟨fun h => hz.1 (h.trans yz), fun h => hx.2 (xy.trans h)⟩

include chain in
theorem sub {a b i j : ℕ} (ai : a ≤ i) (jb : j ≤ b) :
    L c a b ⊆ L c i j := by
  intro x hx
  rw [mem] at *
  exact ⟨fun h => hx.1 ((chain ai).trans h), fun h => hx.2 (h.trans (chain jb))⟩

/-- Removing left endpoints leaves the smaller link as an ideal. -/
theorem left_ideal {a b i : ℕ} {x y : α}
    (hx : x ∈ L c i b) (hy : y ∈ L c a b) (h : x ≤ y) : x ∈ L c a b := by
  rw [mem] at *
  exact ⟨fun f => hy.1 (f.trans h), hx.2⟩

/-- Removing right endpoints leaves the smaller link as a filter. -/
theorem right_filter {a b j : ℕ} {x y : α}
    (hx : x ∈ L c a b) (hy : y ∈ L c a j) (h : x ≤ y) : y ∈ L c a b := by
  rw [mem] at *
  exact ⟨hy.1, fun f => hx.2 (h.trans f)⟩

theorem opposite {a b i j : ℕ} (ai : a ≤ i) (jb : j ≤ b)
    (mono : Monotone c) :
    L c a j ∩ L c i b = L c a b := by
  apply Subset.antisymm
  · intro x h
    obtain ⟨hl, hr⟩ := mem_inter.mp h
    exact (mem c).mpr ⟨((mem c).mp hl).1, ((mem c).mp hr).2⟩
  · exact subset_inter (sub c mono le_rfl jb) (sub c mono ai le_rfl)

include chain in
theorem rectangle {a b i j : ℕ} (ai : a ≤ i) (jb : j ≤ b) :
    #(L c a j) + #(L c i b) ≤ #(L c i j) + #(L c a b) := by
  rw [← card_union_add_card_inter, opposite c ai jb chain]
  exact Nat.add_le_add_right (card_le_card
    (union_subset (sub c chain ai le_rfl) (sub c chain le_rfl jb))) _

/-- A table computed from the diagonal and first upper diagonal. -/
def soundRows (d : ℕ) (z : ℕ → ℕ → ℕ) : Prop :=
  (∀ i, z i i = #(L c i (i+d))) ∧
  (∀ i, z i (i+1) = #(L c i (i+1+d))) ∧
  (∀ i b, b ≤ i → z (i+1) b + z i (i+1) ≤ z i b + z (i+1) (i+1)) ∧
  (∀ a j, a < j → z a (j+1) ≤ (z a j + z j (j+1)) - z j j)

include chain in
theorem lower {d : ℕ} {z : ℕ → ℕ → ℕ} (h : soundRows c d z) (a b : ℕ) :
    z a b ≤ #(L c a (b+d)) := by
  obtain ⟨diag,adj,down,up⟩ := h
  rcases le_total b a with lo | hi
  · induction a, lo using Nat.le_induction with
    | base => exact (diag b).le
    | succ i ib ih =>
      have step := down i b ib
      rw [adj,diag] at step
      -- To expand the union, take the opposite corner of the rectangle.
      have R' := rectangle c chain (Nat.le_succ i)
        (Nat.add_le_add_right (ib.trans (Nat.le_succ i)) d)
      simp only [Nat.succ_eq_add_one] at R'
      omega
  · induction b, hi using Nat.le_induction with
    | base => exact (diag a).le
    | succ j aj ih =>
      rcases eq_or_lt_of_le aj with rfl | aj'
      · exact (adj _).le
      have step := up a j aj'
      rw [adj,diag] at step
      have R := rectangle c chain aj (Nat.add_le_add_right (Nat.le_succ j) d)
      simp only [Nat.succ_eq_add_one] at R
      omega

#print axioms whole
#print axioms convex
#print axioms left_ideal
#print axioms right_filter
#print axioms opposite
#print axioms lower
end
end IrvingLeather.ChainWindows
