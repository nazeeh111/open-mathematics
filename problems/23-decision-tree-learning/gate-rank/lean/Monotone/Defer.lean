import Monotone.Rank
import Mathlib.Data.Set.Basic

/-! A control probe carries a prediction. The data alphabet can contain
individual cheap bits and symbols standing for costly requests. At a
prefix the control words are constrained only by the real answers. -/
namespace CubeTree.Defer

variable {C D I : Type}

abbrev Program (C D : Type) := CubeTree.Tree ((C × Bool) ⊕ D)

def input (x : C → Bool) (y : D → Bool) : (C × Bool) ⊕ D → Bool
| .inl (i,_) => x i
| .inr i => y i

def side {α : Type} (l r : α) (b : Bool) := if b then r else l

def wrong (x : C → Bool) (y : D → Bool) : Program C D → ℕ
| .leaf _ => 0
| .ask (.inl (i,a)) l r =>
    (if x i = a then 0 else 1) + side (wrong x y l) (wrong x y r) (x i)
| .ask (.inr i) l r => side (wrong x y l) (wrong x y r) (y i)

def charge (w : D → ℕ) (x : C → Bool) (y : D → Bool) : Program C D → ℕ
| .leaf _ => 1
| .ask (.inl (i,_)) l r => side (charge w x y l) (charge w x y r) (x i)
| .ask (.inr i) l r => w i * side (charge w x y l) (charge w x y r) (y i)

inductive Prefix (t : Program C D) (y : D → Bool) :
    Program C D → Set (C → Bool) → ℕ → Prop where
| start : Prefix t y t Set.univ 0
| control {a i l r S m} (b : Bool) : Prefix t y (.ask (.inl (i,a)) l r) S m →
    Prefix t y (side l r b) {x ∈ S | x i = b} (m + if b = a then 0 else 1)
| data {j l r S m} : Prefix t y (.ask (.inr j) l r) S m →
    Prefix t y (side l r (y j)) S m

theorem continuation {t q : Program C D} {S : Set (C → Bool)} {m : ℕ}
    {y : D → Bool} (path : Prefix t y q S m) (x : C → Bool) (ok : x ∈ S) :
    t.eval (input x y) = q.eval (input x y) ∧
    wrong x y t = m + wrong x y q := by
  induction path with
  | start => simp
  | @control a i l r S m b _ ih =>
    obtain ⟨first,second⟩ := ih ok.1
    rw [first,second,Tree.eval,wrong,input,ok.2,Nat.add_assoc]
    cases b <;> simp [side]
  | @data j l r S m _ ih =>
    obtain ⟨first,second⟩ := ih ok
    rw [first,second,Tree.eval,wrong,input]
    cases y j <;> simp [side]

theorem positive (w : D → ℕ) (pos : ∀ i, 0 < w i)
    (x : C → Bool) (y : D → Bool) (t : Program C D) :
    0 < charge w x y t := by
  induction t with
  | leaf => exact Nat.one_pos
  | ask a l r hl hr =>
    rcases a with ⟨i,b⟩|i
    · rw [charge,side]; split <;> assumption
    · rw [charge]
      apply Nat.mul_pos (pos i)
      rw [side]; split <;> assumption

theorem needed (w : D → ℕ) (pos : ∀ i, 0 < w i)
    (x : C → Bool) (y z : D → Bool) (i : D)
    (agree : ∀ j, j ≠ i → y j = z j) (t : Program C D)
    (flip : t.eval (input x y) ≠ t.eval (input x z)) :
    w i ≤ charge w x y t := by
  induction t with
  | leaf => exact (flip rfl).elim
  | ask a l r hl hr =>
    rcases a with ⟨j,b⟩|j
    · simp only [Tree.eval,input] at flip
      rw [charge,side]
      split at flip <;> simp_all
    · rw [charge]
      by_cases h : j = i
      · subst j
        apply Nat.le_mul_of_pos_right
        rw [side]; split <;> exact positive w pos x y _
      · apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (pos j))
        simp only [Tree.eval,input,← agree j h] at flip
        rw [side]
        split at flip <;> simp_all

/-- A consistent control word exposing the indicated data symbol
suffices, whether or not that symbol has been queried already. -/
theorem prefix_bound (w : D → ℕ) (pos : ∀ i, 0 < w i)
    {t q : Program C D} {S : Set (C → Bool)} {m : ℕ} {y : D → Bool}
    (path : Prefix t y q S m) (i : D) (x : C → Bool) (hx : x ∈ S)
    (z : D → Bool) (agree : ∀ j, j ≠ i → y j = z j)
    (flip : t.eval (input x y) ≠ t.eval (input x z))
    (v : ℕ) (limit : ∀ u, 2 ^ wrong u y t * charge w u y t ≤ 2*v) :
    2^m * w i ≤ 2*v := by
  have carry := (continuation path x hx).2
  have le : m ≤ wrong x y t := by omega
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le)
    (needed w pos x y z i agree t flip)).trans (limit x)

def simple (z : I → (D → Bool) → Bool) (h : (D → Bool) → Bool) :=
  (∃ a, ∀ d, h d = a) ∨ (∃ i, h = z i)

def separate (z : I → (D → Bool) → Bool) :=
  ∀ i j, i ≠ j → ∃ d, z i d = true ∧ z j d = false

theorem lower_corner {z : I → (D → Bool) → Bool} (sep : separate z)
    {i j : I} (ne : i ≠ j) (h : (D → Bool) → Bool) (shape : simple z h)
    (small : ∀ d, h d = true → z i d = true ∧ z j d = true) :
    ∀ d, h d = false := by
  rcases shape with ⟨c,hc⟩ | ⟨k,rfl⟩
  · cases c
    · exact hc
    · obtain ⟨d,_,hd⟩ := sep i j ne
      exact (Bool.false_ne_true (hd.symm.trans (small d (hc d)).2)).elim
  · by_cases e : k = i
    · subst k
      obtain ⟨d,hi,hj⟩ := sep i j ne
      exact (Bool.false_ne_true (hj.symm.trans (small d hi).2)).elim
    · obtain ⟨d,hk,hi⟩ := sep k i e
      exact (Bool.false_ne_true (hi.symm.trans (small d hk).1)).elim

theorem upper_corner {z : I → (D → Bool) → Bool} (sep : separate z)
    {i j : I} (ne : i ≠ j) (h : (D → Bool) → Bool) (shape : simple z h)
    (large : ∀ d, (z i d = true ∨ z j d = true) → h d = true) :
    ∀ d, h d = true := by
  rcases shape with ⟨c,hc⟩ | ⟨k,rfl⟩
  · cases c
    · obtain ⟨d,hd,_⟩ := sep i j ne
      exact (Bool.false_ne_true ((hc d).symm.trans (large d (.inl hd)))).elim
    · exact hc
  · by_cases e : k = j
    · subst k
      obtain ⟨d,hi,hj⟩ := sep i j ne
      exact (Bool.false_ne_true (hj.symm.trans (large d (.inl hi)))).elim
    · obtain ⟨d,hj,hk⟩ := sep j k (Ne.symm e)
      exact (Bool.false_ne_true (hk.symm.trans (large d (.inr hj)))).elim

/-- At a simulated leaf the two extremal control words cannot
sandwich distinct data projections. -/
theorem one_left {t : Program C D} {S : Set (C → Bool)} {m : ℕ} {y : D → Bool}
    {b : Bool} (path : Prefix t y (.leaf b) S m)
    {z : I → (D → Bool) → Bool} (sep : separate z)
    (L U : C → Bool) (low : L ∈ S) (high : U ∈ S)
    (lo : simple z (fun d => t.eval (input L d)))
    (hi : simple z (fun d => t.eval (input U d)))
    {i j : I}
    (lower : ∀ d, t.eval (input L d) = true → z i d = true ∧ z j d = true)
    (upper : ∀ d, (z i d = true ∨ z j d = true) → t.eval (input U d) = true) :
    i = j := by
  by_contra ne
  have x := lower_corner sep ne _ lo lower y
  have z' := upper_corner sep ne _ hi upper y
  have a := (continuation path L low).1
  have c := (continuation path U high).1
  exact Bool.false_ne_true (x.symm.trans (a.trans (c.symm.trans z')))

end CubeTree.Defer
