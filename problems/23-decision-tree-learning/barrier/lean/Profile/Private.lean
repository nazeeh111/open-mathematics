import Profile.Lift

/-! Private selectors for the cubic embedding. A wire at height zero
is the final sign. Above height zero the routing bit is followed by
one of two selectors on disjoint sets of wires. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section
namespace Profile.Private

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6000

def Wire : ℕ → Type
  | 0 => Unit
  | h+1 => Option (Wire h ⊕ Wire h)

def wireFintype : (h : ℕ) → Fintype (Wire h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h+1 =>
    letI : Fintype (Wire h) := wireFintype h
    inferInstanceAs (Fintype (Option (Wire h ⊕ Wire h)))

instance (h : ℕ) : Fintype (Wire h) := wireFintype h

abbrev q (h : ℕ) := 2^(h+1)

theorem wire_count (h : ℕ) : Fintype.card (Wire h)+1 = q h := by
  induction h with
  | zero => change Fintype.card Unit + 1 = 2; simp
  | succ h ih =>
    change Fintype.card (Option (Wire h ⊕ Wire h)) + 1 = _
    rw [Fintype.card_option,Fintype.card_sum]
    unfold q at ih ⊢
    rw [pow_succ _ (h+1)]
    omega

def left (h : ℕ) (i : Wire h) : Wire (h+1) := some (Sum.inl i)
def right (h : ℕ) (i : Wire h) : Wire (h+1) := some (Sum.inr i)

def selector : (h : ℕ) → DT (Wire h)
  | 0 => .ask () (.leaf false) (.leaf true)
  | h+1 => .ask none (move (left h) (selector h)) (move (right h) (selector h))

theorem leaves (h : ℕ) : (selector h).leaves = q h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [selector,UniformBarrier.Tree.leaves,move_leaf,move_leaf,ih]
    exact (two_mul (q h)).symm.trans (pow_succ' 2 (h+1)).symm

def terminal : (h : ℕ) → Wire h → Bool
  | 0, _ => true
  | _h+1, none => false
  | h+1, some (.inl i) => terminal h i
  | h+1, some (.inr i) => terminal h i

theorem invert (h : ℕ) (x : Input (Wire h)) :
    (selector h).run (fun i => x i != terminal h i) = !(selector h).run x := by
  induction h with
  | zero =>
    cases hx : x () <;> simp [selector,UniformBarrier.Tree.run,terminal,hx]
  | succ h ih =>
    rw [selector,UniformBarrier.Tree.run,UniformBarrier.Tree.run,move_run,move_run,move_run,move_run]
    cases hx : x none with
    | false =>
      simpa only [terminal,Bool.bne_false,Bool.false_eq_true,if_false,right,left] using
        ih (fun i => x (left h i))
    | true =>
      simpa only [terminal,Bool.bne_false,if_true,right,left] using
        ih (fun i => x (right h i))

variable {I A R : Type} {h : ℕ}

def mask (e : Wire h ↪ R) (r : R) :=
  decide (∃ i, e i = r ∧ terminal h i = true)

theorem mask_on_wire (e : Wire h ↪ R) (i : Wire h) : mask e (e i) = terminal h i := by
  simp [mask,e.injective.eq_iff]

def toggle (e : Wire h ↪ R) : Input R ≃ Input R where
  toFun x r := x r != mask e r
  invFun x r := x r != mask e r
  left_inv x := by
    funext r
    exact (show ∀ z v : Bool, ((z != v) != v) = z by decide) (x r) (mask e r)
  right_inv x := by
    funext r
    exact (show ∀ z v : Bool, ((z != v) != v) = z by decide) (x r) (mask e r)

theorem fair [Fintype R] [DecidableEq R] (e : Wire h ↪ R) :
    2*count (move e (selector h)).run = Fintype.card (Input R) := by
  let p := (move e (selector h)).run
  have swap : ∀ x, p (toggle e x) = !p x := by
    intro x
    unfold p
    rw [move_run,move_run]
    change (selector h).run (fun i => x (e i) != mask e (e i)) = _
    simp only [mask_on_wire]
    exact invert h _
  have eq : count p = count (fun x => !p x) := by
    unfold count
    simp only [card_filter]
    rw [← Equiv.sum_comp (toggle e)]
    simp only [swap]
  change 2*count p = _
  rw [two_mul]
  exact (congrArg (fun z => count p + z) eq).trans (count_complement p)

def atAddress (e : (Input A × Wire h) ↪ R) (a : Input A) : Wire h ↪ R where
  toFun i := e (a,i)
  inj' := fun _ _ eq => (Prod.mk.inj (e.injective eq)).2

def fill (e : (Input A × Wire h) ↪ R) (a : Input A) : DT R :=
  move (atAddress e a) (selector h)

abbrev Address (h : ℕ) := Fin (2*(h+1))
abbrev Spare (I : Type) [Fintype I] (h : ℕ) :=
  Fin (q h ^ 3 - (Fintype.card I + 1 + 2*(h+1)))
abbrev Cube (I : Type) [Fintype I] (h : ℕ) := Big I (Address h) (Spare I h)

theorem addresses (h : ℕ) : Fintype.card (Input (Address h)) = q h ^ 2 := by
  simp only [Input,Address,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,q]
  rw [mul_comm, pow_mul]

variable [Fintype I]

theorem room (roomBits : Fintype.card I + 2 ≤ q h) :
    Fintype.card I + 1 + 2*(h+1) + Fintype.card (Input (Address h) × Wire h) ≤ q h ^ 3 := by
  rw [Fintype.card_prod,addresses]
  have addr : 2*(h+1) ≤ q h := by
    rw [q,pow_succ']
    exact Nat.mul_le_mul_left _ (show h+1 ≤ 2^h from Nat.lt_two_pow_self)
  have twice : 2*q h ≤ q h ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have cost := Nat.mul_le_mul_left (q h ^ 2) (wire_count h).le
  rw [mul_add,mul_one,← pow_succ,show (2:ℕ)+1 = 3 by decide] at cost
  omega

theorem size (roomBits : Fintype.card I + 2 ≤ q h) :
    Fintype.card (Cube I h) = q h ^ 3 := by
  have := room roomBits
  simp only [Cube,Big,Padded,Fintype.card_sum,Fintype.card_option,Address,Spare,Fintype.card_fin]
  omega

theorem slots (roomBits : Fintype.card I + 2 ≤ q h) :
    Nonempty ((Input (Address h) × Wire h) ↪ Spare I h) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  have := room roomBits
  omega

end Profile.Private
