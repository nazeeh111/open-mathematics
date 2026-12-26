import Direct.SliceLevels

/-! Fresh trees, rank and weighted path length. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I J : Type}

inductive Tree (I : Type)
  | leaf (b : Bool)
  | ask (i : I) (zero one : Tree I)

def combine (a b : ℕ) := if a = b then a+1 else max a b

theorem sides (a b : ℕ) :
    a ≤ combine a b ∧ b ≤ combine a b ∧
    (a < combine a b ∨ b < combine a b) := by
  unfold combine
  split <;> omega

theorem steps (a b r : ℕ) (h : r ≤ combine a b) :
    r ≤ a ∨ r ≤ b ∨ (a+1 = r ∧ b+1 = r) := by
  unfold combine at h
  split at h <;> omega

def Tree.read : Tree I → (I → Bool) → Bool
  | .leaf b, _ => b
  | .ask i l r, x => if x i then r.read x else l.read x

/-- Emit the equations of the evaluation function here, so that
consumers in independent modules share their kernel declarations. -/
theorem Tree.read_ask (i : I) (l r : Tree I) (x : I → Bool) :
    (Tree.ask i l r).read x = if x i then r.read x else l.read x := by
  rw [Tree.read]

def Tree.rank : Tree I → ℕ
  | .leaf _ => 0
  | .ask _ l r => combine l.rank r.rank

def Tree.volume : Tree I → ℕ
  | .leaf _ => 1
  | .ask _ l r => l.volume + r.volume

theorem rank_volume (t : Tree I) : 2^t.rank ≤ t.volume := by
  induction t with
  | leaf => simp [Tree.rank, Tree.volume]
  | ask i l r x y =>
    rw [Tree.rank, Tree.volume, combine]
    split
    · rename_i h
      rw [pow_succ]
      rw [h] at x ⊢
      omega
    · rcases le_total l.rank r.rank with e|e
      · rw [max_eq_right e]
        omega
      · rw [max_eq_left e]
        omega

def Tree.only (t : Tree I) (P : I → Prop) : Prop :=
  match t with
  | .leaf _ => True
  | .ask i l r => P i ∧ l.only P ∧ r.only P

def Tree.fresh : Tree I → Prop
  | .leaf _ => True
  | .ask i l r =>
    l.fresh ∧ r.fresh ∧ l.only (· ≠ i) ∧ r.only (· ≠ i)

theorem Tree.only_mono (t : Tree I) {P Q : I → Prop}
    (a : t.only P) (h : ∀ i, P i → Q i) : t.only Q := by
  induction t with
  | leaf => trivial
  | ask i l r x y =>
    rw [Tree.only] at a ⊢
    exact ⟨h _ a.1, x a.2.1, y a.2.2⟩

def Tree.depth (w : I → ℕ) : Tree I → ℕ
  | .leaf _ => 0
  | .ask i l r => w i + max (l.depth w) (r.depth w)

theorem Tree.depth_mono (t : Tree I) {w v : I → ℕ}
    (e : t.only fun i => w i ≤ v i) : t.depth w ≤ t.depth v := by
  induction t with
  | leaf => exact le_rfl
  | ask i l r x y =>
    rw [Tree.only] at e
    rw [Tree.depth, Tree.depth]
    exact Nat.add_le_add e.1 (max_le_max (x e.2.1) (y e.2.2))

/-- A single coordinate is charged at most once in a fresh tree. -/
theorem Tree.raise_one (t : Tree I) (fr : t.fresh) (i : I)
    {w v : I → ℕ} {d : ℕ} (cost : w i ≤ v i + d)
    (other : ∀ j, j ≠ i → w j ≤ v j) : t.depth w ≤ t.depth v + d := by
  induction t with
  | leaf => simp [Tree.depth]
  | ask j l r x y =>
    rw [Tree.fresh] at fr
    rw [Tree.depth, Tree.depth]
    by_cases h : j = i
    · subst j
      have p : l.depth w ≤ l.depth v := l.depth_mono (l.only_mono fr.2.2.1 other)
      have q : r.depth w ≤ r.depth v := r.depth_mono (r.only_mono fr.2.2.2 other)
      omega
    · have p := x fr.1
      have q := y fr.2.1
      have a := other _ h
      omega

theorem Tree.depth_scale (t : Tree I) {w v : I → ℕ}
    (c : ℕ) (e : ∀ i, w i ≤ c * v i) : t.depth w ≤ c * t.depth v := by
  induction t with
  | leaf => simp [Tree.depth]
  | ask i l r x y =>
    rw [Tree.depth, Tree.depth, Nat.mul_add]
    exact Nat.add_le_add (e i) (max_le
      (x.trans (Nat.mul_le_mul_left c (le_max_left ..)))
      (y.trans (Nat.mul_le_mul_left c (le_max_right ..))))

end Direct.Budget
