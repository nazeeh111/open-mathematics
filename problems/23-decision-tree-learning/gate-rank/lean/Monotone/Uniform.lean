import Monotone.Rank
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Actual uniform inputs, without independence assumptions on the choice of queries. -/
namespace CubeTree.Tree

open Finset
variable {I : Type} [DecidableEq I]

def toggle (i : I) (x : I → Bool) : I → Bool := fun j => if i = j then !x j else x j

def turn (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun := toggle i
  invFun := toggle i
  left_inv := by intro x; funext j; by_cases h : i = j <;> simp [toggle,h]
  right_inv := by intro x; funext j; by_cases h : i = j <;> simp [toggle,h]

theorem flip_long (t : Tree I) (i : I) (x : I → Bool) (d : ℕ) (h : t.omitBit i) :
    t.long (toggle i x) d = t.long x d := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | leaf _ => rfl
    | ask j a b =>
      obtain ⟨ne,ha,hb⟩ := h
      have e : toggle i x j = x j := by simp [toggle,ne]
      simp only [long, e, ih a ha, ih b hb]

variable [Fintype I]

def deep (t : Tree I) (d : ℕ) := univ.filter fun x : I → Bool => t.long x d

def bad (t : Tree I) (f : (I → Bool) → Bool) :=
  univ.filter fun x : I → Bool => t.eval x ≠ f x

theorem recurrence (a b : Tree I) (i : I) (d : ℕ) (ha : a.omitBit i) (hb : b.omitBit i) :
    2 * ((ask i a b).deep (d+1)).card = (a.deep d).card + (b.deep d).card := by
  let m : (I → Bool) → ℕ := fun x => if (ask i a b).long x (d+1) then 1 else 0
  have card_id (t : Tree I) (e : ℕ) :
      (t.deep e).card = ∑ x, if t.long x e then 1 else 0 := by
    rw [← sum_filter]; simp [deep]
  rw [card_id, card_id, card_id, two_mul]
  conv_lhs =>
    rhs
    rw [← Equiv.sum_comp (turn i) m]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  change m x + m (toggle i x) = _
  have e : toggle i x i = !x i := by simp [toggle]
  cases hi : x i <;> simp [m,long,e,hi,flip_long a i x d ha,flip_long b i x d hb,Nat.add_comm]

theorem volume (t : Tree I) (d : ℕ) (fresh_t : t.fresh) :
    4^d * (t.deep d).card ≤ 3^d * 2^t.rank * Fintype.card (I → Bool) := by
  induction d generalizing t with
  | zero =>
    simp only [pow_zero, one_mul]
    exact (card_le_univ _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  | succ d ih =>
    cases t with
    | leaf z => simp [deep,long]
    | ask i a b =>
      obtain ⟨ha,hb,fa,fb⟩ := fresh_t
      have pair := Nat.add_le_add (ih a fa) (ih b fb)
      let N := Fintype.card (I → Bool)
      calc
        _ = 2 * (4^d * (2 * ((ask i a b).deep (d+1)).card)) := by ring
        _ = 2 * (4^d * (a.deep d).card + 4^d * (b.deep d).card) := by
          rw [recurrence a b i d ha hb, mul_add]
        _ ≤ 2 * (3^d * 2^a.rank * N + 3^d * 2^b.rank * N) := Nat.mul_le_mul_left _ pair
        _ = 3^d * (2*(2^a.rank + 2^b.rank)) * N := by ring
        _ ≤ 3^d * (3*2^(fork a.rank b.rank)) * N :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_drop _ _))
        _ = _ := by rw [rank]; dsimp [N]; ring

theorem compile (t : Tree I) (d : ℕ) (fresh_t : t.fresh)
    (f : (I → Bool) → Bool) (early : ∀ x, t.long x d = false → t.eval x = f x) :
    (t.cap d).leaves ≤ 2^d ∧
    4^d * ((t.cap d).bad f).card ≤ 3^d * 2^t.rank * Fintype.card (I → Bool) := by
  refine ⟨cap_size t d, le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (volume t d fresh_t)⟩
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have h := (mem_filter.mp hx).2
  cases e : t.long x d with
  | true => rfl
  | false => exact (h ((agree_short t x d e).trans (early x e))).elim

end CubeTree.Tree
