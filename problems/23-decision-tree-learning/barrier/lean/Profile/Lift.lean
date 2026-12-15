import Profile.Selection
import Barrier.Padding

/-! An address selects the original function with a uniform sign, or
an arbitrary local filler tree. The cube is partitioned into address,
fresh sign, free bits and original bits by an explicit equivalence. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped BigOperators Classical
noncomputable section

namespace Profile

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 6000

abbrev Big (I A R : Type) := Padded I (A ⊕ R)
abbrev Freeze (R : Type) := Bool × Input R

variable {I A R C : Type} {q m : ℕ}

def first (A : Type) : Input A := fun _ => false

def addrBit (I R : Type) (a : A) : Big I A R := .inr (some (.inl a))
def freeBit (I A : Type) (r : R) : Big I A R := .inr (some (.inr r))

def address (x : Input (Big I A R)) : Input A := fun i => x (addrBit I R i)
def residual (x : Input (Big I A R)) : Input R := fun i => x (freeBit I A i)

def point (a : Input A) (v : Freeze R) (x : Input I) :=
  extendInput v.1 (Sum.elim a v.2) x

def layout (I A R : Type) :
    (Input A × (Freeze R × Input I)) ≃ Input (Big I A R) where
  toFun y := point y.1 y.2.1 y.2.2
  invFun x := (address x, (x (.inr none), residual x), fun i => x (.inl i))
  left_inv _ := rfl
  right_inv x := by
    funext i
    rcases i with j | (_ | (a | r)) <;> rfl

def decode (h : DT (Big I A R)) (v : Freeze R) : DT I :=
  h.onSlice v.1 (Sum.elim (first A) v.2)

theorem decode_size (h : DT (Big I A R)) (v : Freeze R) :
    (decode h v).leaves ≤ h.leaves := h.slice_size _ _

def move {J K : Type} (ι : J → K) : DT J → DT K
  | .leaf z => .leaf z
  | .ask j l r => .ask (ι j) (move ι l) (move ι r)

theorem move_leaf {J K : Type} (ι : J → K) (t : DT J) :
    (move ι t).leaves = t.leaves := by
  induction t <;> simp_all [move,UniformBarrier.Tree.leaves]

theorem move_run {J K : Type} (ι : J → K) (t : DT J) (x : Input K) :
    (move ι t).run x = t.run (fun i => x (ι i)) := by
  induction t <;> simp_all [move,UniformBarrier.Tree.run]

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype R] [DecidableEq R]

theorem large_card (I A R : Type) [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] :
    Fintype.card (Input (Big I A R)) =
      Fintype.card (Input A) * (Fintype.card (Freeze R) * Fintype.card (Input I)) := by
  rw [← Fintype.card_congr (layout I A R),Fintype.card_prod,Fintype.card_prod]

theorem by_address (p : Input (Big I A R) → Bool) :
    count p = ∑ a : Input A, ∑ v : Freeze R, count (fun x => p (point a v x)) := by
  simp only [count,card_filter]
  rw [← Equiv.sum_comp (layout I A R),Fintype.sum_prod_type]
  simp only [layout,Fintype.sum_prod_type]
  rfl

variable (f : Input I → Bool) (fill : Input A → DT R)

/-- Outside the first address the oracle uses only a public tree.
At the first address it makes one query and flips by the sign. -/
def lift (x : Input (Big I A R)) : Bool :=
  if address x = first A then balanced (A ⊕ R) f x
  else (fill (address x)).run (residual x)

omit [Fintype I] [DecidableEq I] [DecidableEq A] [Fintype R] [DecidableEq R] in
theorem payload (v : Freeze R) (x : Input I) :
    lift f fill (point (first A) v x) = (f x != v.1) := by
  rw [lift,if_pos (show address (point (first A) v x) = first A from rfl)]
  rfl

omit [Fintype I] [DecidableEq I] [DecidableEq A] [Fintype R] [DecidableEq R] in
theorem filler {a : Input A} (h : a ≠ first A) (v : Freeze R) (x : Input I) :
    lift f fill (point a v x) = (fill a).run v.2 := by
  rw [lift,if_neg (show address (point a v x) ≠ first A from h)]
  rfl

theorem lift_balanced (fair : ∀ a ≠ first A, 2*count (fill a).run = Fintype.card (Input R)) :
    2 * count (lift f fill) = Fintype.card (Input (Big I A R)) := by
  let V := Fintype.card (Freeze R) * Fintype.card (Input I)
  have step (a : Input A) :
      2 * (∑ v : Freeze R, count (fun x => lift f fill (point a v x))) = V := by
    by_cases h : a = first A
    · subst a
      have pair : (fun x => f x != true) = (fun x => !f x) := by
        funext x; cases f x <;> rfl
      have single : (fun x => f x != false) = f := by
        funext x; cases f x <;> rfl
      simp only [payload,Fintype.sum_prod_type,Fintype.sum_bool,pair,single]
      simp only [V,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,
        Fintype.card_prod,Fintype.card_bool]
      linarith only [Nat.mul_le_mul_left (Fintype.card (Input R)) (count_complement f).le,
        Nat.mul_le_mul_left (Fintype.card (Input R)) (count_complement f).ge]
    have each (r : Input R) :
        count (fun _ : Input I => (fill a).run r) =
          (if (fill a).run r = true then 1 else 0) * Fintype.card (Input I) := by
      cases e : (fill a).run r <;> simp [count,e]
    have block (z : Bool) :
        (∑ r : Input R, count (fun x => lift f fill (point a (z,r) x))) =
          count (fill a).run * Fintype.card (Input I) := by
      simp only [filler f fill h,each,← Finset.sum_mul]
      rw [← card_filter]
      rfl
    rw [Fintype.sum_prod_type,Fintype.sum_bool,block,block]
    unfold V
    rw [Fintype.card_prod,Fintype.card_bool]
    linarith only [congrArg (fun z => z*Fintype.card (Input I)) (fair a h)]
  rw [by_address,large_card,Finset.mul_sum]
  simp only [step,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,V]

omit [Fintype I] [Fintype R] in
theorem lift_small (slots : Fintype.card (Input A) = q^2)
    (payloadSize : ∃ t : DT I, 2*t.leaves ≤ q ∧ ∀ x, t.run x = f x)
    (fillSize : ∀ a ≠ first A, (fill a).leaves ≤ q) :
    ∃ t : DT (Big I A R), t.leaves ≤ q^3 ∧ ∀ y, t.run y = lift f fill y := by
  let S := univ.image (addrBit I R (A := A))
  let Q := fun x => lift f fill x = true
  have after : ∀ a, ∃ t : DT (Big I A R), t.leaves ≤ q ∧
      ∀ x, True → Agrees S x a → (t.run x = true ↔ Q x) := by
    intro a
    have addr : ∀ x, Agrees S x a → address x = address a := by
      intro x ha
      funext i
      exact ha _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    by_cases hz : address a = first A
    · obtain ⟨p,small,run⟩ := payloadSize
      have made : Builds (fun x => f x = true) p.leaves :=
        ⟨p,le_rfl,fun x => by rw [run]⟩
      obtain ⟨t,ht,ht'⟩ := made.padded (A ⊕ R)
      refine ⟨t,ht.trans small,fun y _ hy => ?_⟩
      simpa only [Q,lift,addr y hy,hz,if_true] using ht' y
    refine ⟨move (freeBit I A) (fill (address a)),?_,fun y _ hy => ?_⟩
    · rw [move_leaf]; exact fillSize _ hz
    simp only [Q,lift,addr y hy,if_neg hz,move_run]
    rfl
  obtain ⟨t,ht,ok⟩ := read_on S (fun _ => True) Q q after
  refine ⟨t,ht.trans ?_,fun y => Bool.eq_iff_iff.mpr (ok y trivial)⟩
  have bound : S.card ≤ Fintype.card A := card_image_le.trans_eq card_univ
  have countA : (2:ℕ)^Fintype.card A = q^2 := by
    simpa only [Input,Fintype.card_fun,Fintype.card_bool] using slots
  exact (Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide : 0 < 2) bound)).trans_eq
    (by rw [countA]; ring)

theorem slice_errors (h : DT (Big I A R)) :
    ∑ v : Freeze R, errors f (decode h v) ≤ errors (lift f fill) h := by
  let bad := fun y => (h.run y != lift f fill y)
  have same : ∀ v : Freeze R, errors f (decode h v) =
      count (fun x => bad (point (first A) v x)) := by
    have flip : ∀ a b z : Bool, ((a != z) != b) = (a != (b != z)) := by decide
    intro v
    simp only [errors,count,decode,UniformBarrier.Tree.slice_run,bad,payload,flip]
    rfl
  change _ ≤ count bad
  simp only [same]
  rw [by_address]
  exact single_le_sum (s := univ)
    (f := fun a => ∑ v : Freeze R, count (fun x => bad (point a v x)))
    (fun _ _ => Nat.zero_le _) (mem_univ (first A))

theorem conditional_error (h : DT (Big I A R)) (slots : Fintype.card (Input A) = q^2)
    (hm : 0 < m) (wide : 64*m ≤ q)
    (good : q^3 * errors (lift f fill) h ≤ Fintype.card (Input (Big I A R))) :
    64*m * (∑ v : Freeze R, errors f (decode h v)) ≤
      Fintype.card (Freeze R) * Fintype.card (Input I) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 from Nat.pow_pos (by omega))
  rw [large_card,slots,show (q^3 : ℕ) = q^2*q by ring] at good
  rw [← mul_assoc]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ wide) (slice_errors f fill h)).trans good

/-- Under the 2/3 guarantee for the lifted target, two independent
calls and 8m further labels return an ordinary tree within 1/m on at
least 47/64 of the enlarged tape space. Inactive slots are arbitrary. -/
theorem decode_two [Fintype C] (H : C → DT (Big I A R))
    (slots : Fintype.card (Input A) = q^2) (hm : 0 < m) (wide : 64*m ≤ q)
    (learn : 2*Fintype.card C ≤ 3 * (univ.filter fun a =>
      q^3 * errors (lift f fill) (H a) ≤ Fintype.card (Input (Big I A R))).card) :
    47 * Fintype.card (Tape C (Freeze R) I m × Tape C (Freeze R) I m) ≤
      64 * (univ.filter fun z : Tape C (Freeze R) I m × Tape C (Freeze R) I m =>
        m * errors f (selectTree f (fun a => decode (H a)) z) ≤ Fintype.card (Input I)).card := by
  exact choose_two f (fun a => decode (H a)) _ learn
    (fun a ha => conditional_error f fill (H a) slots hm wide (mem_filter.mp ha).2)

end Profile
