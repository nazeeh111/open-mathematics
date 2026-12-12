import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

namespace UniformBarrier

abbrev Input (I : Type) := I → Bool

/-- Ordinary binary decision trees. Repeated queries are allowed. -/
inductive Tree (I : Type) where
  | leaf : Bool → Tree I
  | ask : I → Tree I → Tree I → Tree I

variable {I : Type}

def Tree.leaves : Tree I → ℕ
  | .leaf _ => 1
  | .ask _ l r => l.leaves + r.leaves

def Tree.run : Tree I → Input I → Bool
  | .leaf v, _ => v
  | .ask i l r, x => if x i then r.run x else l.run x

variable [DecidableEq I]

def Agrees (S : Finset I) (x y : Input I) : Prop :=
  ∀ i ∈ S, x i = y i

def overwrite (S : Finset I) (x : Input I) (p : S → Bool) : Input I :=
  fun i => if hi : i ∈ S then p ⟨i, hi⟩ else x i

variable [Fintype I]

/-- Pinning k coordinates leaves at most the 2^(-k) fraction of the cube. -/
theorem pinned_bound (C : Finset (Input I)) (S : Finset I) (a : Input I)
    (hc : ∀ x ∈ C, Agrees S x a) :
    C.card * 2 ^ S.card ≤ Fintype.card (Input I) := by
  let f : C × (S → Bool) → Input I := fun z => overwrite S z.1.val z.2
  suffices hinj : Function.Injective f by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hinj
  rintro ⟨⟨x,hx⟩,p⟩ ⟨⟨y,hy⟩,q⟩ h
  refine Prod.ext (Subtype.ext ?_) ?_
  funext i
  by_cases hi : i ∈ S
  · exact (hc x hx i hi).trans (hc y hy i hi).symm
  · simpa [f, overwrite, hi] using congrFun h i
  funext i
  simpa [f, overwrite] using congrFun h i.val

omit [Fintype I] in
/-- If overwriting a fixed set of k coordinates takes C into E, then C has
at most 2^k times as many points as E. -/
theorem refill_bound (C E : Finset (Input I)) (S : Finset I) (a : Input I)
    (he : ∀ x ∈ C, overwrite S x (fun i => a i) ∈ E) :
    C.card ≤ E.card * 2 ^ S.card := by
  let f : C → E × (S → Bool) := fun x =>
    (⟨_, he x.val x.property⟩, fun i => x.val i)
  suffices hinj : Function.Injective f by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hinj
  intro x y h
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ S
  · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩
  · simpa [f, overwrite, hi] using congrFun (congrArg (fun z => z.1.val) h) i

/-- A cube cell, allowing an inconsistent (empty) transcript. -/
def Cell (C : Finset (Input I)) (S : Finset I) : Prop :=
  ∀ x ∈ C, ∀ y, y ∈ C ↔ Agrees S y x

omit [Fintype I] in
theorem Cell.branch {C : Finset (Input I)} {S : Finset I} (hc : Cell C S)
    (i : I) (v : Bool) :
    Cell (C.filter fun x => x i = v) (insert i S) := by
  intro x hx y
  obtain ⟨hxc,hxv⟩ := mem_filter.mp hx
  simp [hc x hxc y, Agrees, hxv, and_comm]

private theorem split_count {X : Type} (C : Finset X) (p l r : X → Bool) :
    (C.filter fun x => (if p x then r x else l x) = true).card =
    ((C.filter fun x => p x = false).filter fun x => l x = true).card +
    ((C.filter fun x => p x = true).filter fun x => r x = true).card := by
  let E := C.filter fun x => (if p x then r x else l x) = true
  have h := filter_card_add_filter_neg_card_eq_card (s := E) (fun x => p x = false)
  refine h.symm.trans (congrArg₂ Nat.add (congrArg Finset.card ?_) (congrArg Finset.card ?_))
  all_goals ext x; cases hx : p x <;> simp [E, hx]

/-- From any pinning of at most D coordinates one can force a one
by assigning at most W more coordinates, possibly reusing some pins. -/
def DenseOne (f : Input I → Bool) (D W : ℕ) : Prop :=
  ∀ P : Finset I, P.card ≤ D → ∀ x : Input I,
    ∃ S : Finset I, S.card ≤ W ∧ ∃ y, Agrees P y x ∧
      ∀ z, Agrees S z y → f z = true


def Tree.tested (x : Input I) : Tree I → Finset I
  | .leaf _ => ∅
  | .ask i u v => insert i (if x i then v.tested x else u.tested x)

def CanForce (f : Input I → Bool) (W : ℕ) (P : Finset I) (x : Input I) : Prop :=
  ∃ S : Finset I, S.card ≤ W ∧ ∃ y, Agrees P y x ∧
    ∀ z, Agrees S z y → f z = true

/-- We need the forcing condition only along reachable shallow zero paths. -/
def Contact (t : Tree I) (f : Input I → Bool) (D W : ℕ)
    (C : Finset (Input I)) (P : Finset I) : Prop :=
  ∀ x ∈ C, t.run x = false → (P ∪ t.tested x).card ≤ D →
    CanForce f W (P ∪ t.tested x) x

omit [Fintype I] in
theorem cell_count {f : Input I → Bool} {W : ℕ}
    {C : Finset (Input I)} {P : Finset I} (hc : Cell C P)
    (supply : ∀ x ∈ C, CanForce f W P x) :
    C.card ≤ (C.filter fun x => f x = true).card * 2 ^ W := by
  obtain h0 | ⟨x,hx⟩ := C.eq_empty_or_nonempty
  · simp [h0]
  obtain ⟨S,hS,y,hy,hf⟩ := supply x hx
  refine le_trans (refill_bound C _ S y ?_) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hS))
  intro z hz
  refine mem_filter.mpr ⟨(hc x hx _).mpr ?_, hf _ ?_⟩
  · intro i hi
    by_cases hiS : i ∈ S
    · simpa [overwrite, hiS] using hy i hi
    · simpa [overwrite, hiS] using (hc x hx z).mp hz i hi
  · intro i hi
    simp [overwrite, hi]


omit [Fintype I] in
theorem Contact.branch {f : Input I → Bool} {D W : ℕ}
    {C : Finset (Input I)} {P : Finset I} {i : I} {u v : Tree I}
    (h : Contact (.ask i u v) f D W C P) (b : Bool) :
    Contact (if b then v else u) f D W (C.filter fun x => x i = b) (insert i P) := by
  intro x hx
  obtain ⟨hm,hb⟩ := mem_filter.mp hx
  have hstep := h x hm
  cases b <;> simpa [Tree.run, Tree.tested, hb] using hstep

/-- A leaf charge and a uniform error charge control every subtree.
The induction counts distinct queried coordinates, even on redundant paths. -/
theorem Contact.charge {f : Input I → Bool} {D W : ℕ} {t : Tree I}
    {C : Finset (Input I)} {P : Finset I} (hc : Cell C P) (hd : Contact t f D W C P) :
    (C.filter fun x => f x = false).card * 2 ^ D ≤
    t.leaves * Fintype.card (Input I) +
      (C.filter fun x => (t.run x != f x) = true).card * 2 ^ W * 2 ^ D := by
  induction t generalizing C P with
  | leaf v =>
    obtain h0 | ⟨x,hx⟩ := C.eq_empty_or_nonempty
    · simp [h0]
    by_cases sh : P.card ≤ D
    · apply le_trans _ (Nat.le_add_left _ _)
      apply Nat.mul_le_mul_right
      cases v
      · have force : ∀ y ∈ C, CanForce f W P y := by
          intro y hy
          simpa [Tree.run, Tree.tested, sh] using hd y hy
        simpa [Tree.run] using (card_filter_le C (fun x => f x = false)).trans (cell_count hc force)
      · simpa [Tree.run] using Nat.le_mul_of_pos_right
          (C.filter fun x => f x = false).card (show 0 < 2 ^ W by exact Nat.pow_pos (by decide))
    · have hbig := pinned_bound C P x (fun y hy => (hc x hx y).mp hy)
      apply le_trans _ (Nat.le_add_right _ _)
      rw [Tree.leaves, one_mul]
      exact (Nat.mul_le_mul (card_filter_le C _) (Nat.pow_le_pow_right (by decide) (by omega : D ≤ P.card))).trans hbig
  | ask i l r hl hr =>
    have zero_split := split_count C (fun x => x i) (fun x => !f x) (fun x => !f x)
    simp at zero_split
    have err_split := split_count C (fun x => x i) (fun x => l.run x != f x) (fun x => r.run x != f x)
    have e : (C.filter (fun x => ((Tree.ask i l r).run x != f x) = true)) =
        (C.filter (fun x => (if x i then r.run x != f x else l.run x != f x) = true)) := by
      ext x
      cases h : x i <;> simp [Tree.run, h]
    rw [zero_split, e, err_split, Tree.leaves]
    simp only [add_mul]
    linarith only [hl (hc.branch i false) (hd.branch false), hr (hc.branch i true) (hd.branch true)]

/-- On a target with at least half its inputs zero, the contact condition
forces error at least 2^(-W-2) for any tree of at most 2^D/4 leaves. -/
theorem Contact.error {f : Input I → Bool} {D W : ℕ}
    (zeros : Fintype.card (Input I) ≤ 2 * (univ.filter fun x => f x = false).card)
    {t : Tree I} (small : 4 * t.leaves ≤ 2 ^ D)
    (hd : Contact t f D W univ ∅) :
    Fintype.card (Input I) ≤
      4 * (univ.filter fun x => (t.run x != f x) = true).card * 2 ^ W := by
  have hcell : Cell (univ : Finset (Input I)) ∅ := by
    simp [Cell, Agrees]
  have hc := hd.charge hcell
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := D))
  linarith only [hc, Nat.mul_le_mul_right (2^D) zeros, Nat.mul_le_mul_right (Fintype.card (Input I)) small]


theorem DenseOne.error {f : Input I → Bool} {D W : ℕ} (hd : DenseOne f D W)
    (zeros : Fintype.card (Input I) ≤ 2 * (univ.filter fun x => f x = false).card)
    (t : Tree I) (small : 4 * t.leaves ≤ 2 ^ D) :
    Fintype.card (Input I) ≤
      4 * (univ.filter fun x => (t.run x != f x) = true).card * 2 ^ W := by
  apply Contact.error zeros small
  intro x _ _ hs
  exact hd _ hs x

/-- A union of m events with B mandatory pins each has mass at most m / 2^B. -/
theorem guard_bound {J : Type} [Fintype J] (H : J → Input I → Prop)
    [∀ j, DecidablePred (H j)] (B : ℕ) (s : J → Finset I) (a : J → Input I)
    (pins : ∀ j x, H j x → Agrees (s j) x (a j))
    (width : ∀ j, B ≤ (s j).card) :
    ((univ : Finset J).biUnion (fun j => (univ : Finset (Input I)).filter (H j))).card * 2 ^ B ≤
      Fintype.card J * Fintype.card (Input I) := by
  refine le_trans (Nat.mul_le_mul_right _ card_biUnion_le) ?_
  rw [Finset.sum_mul]
  suffices hb : ∀ j ∈ (univ : Finset J), (univ.filter (H j)).card * 2 ^ B ≤ Fintype.card (Input I) by
    simpa using sum_le_card_nsmul univ (fun j => (univ.filter (H j)).card * 2 ^ B) _ hb
  intro j _
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (width j))) ?_
  exact pinned_bound _ _ (a j) (fun x hx => pins j x (mem_filter.mp hx).2)

/-- Finite impossibility of fitting a union with rare guard conditions. -/
theorem guard_error {J : Type} [Fintype J] (H : J → Input I → Prop)
    [∀ j, DecidablePred (H j)] (B : ℕ) (s : J → Finset I) (a : J → Input I)
    (pins : ∀ j x, H j x → Agrees (s j) x (a j))
    (width : ∀ j, B ≤ (s j).card) (rarity : 2 * Fintype.card J ≤ 2 ^ B)
    {D W : ℕ} {f : Input I → Bool} (hf : ∀ x, f x = true ↔ ∃ j, H j x)
    (hd : DenseOne f D W) (t : Tree I) (small : 4 * t.leaves ≤ 2 ^ D) :
    Fintype.card (Input I) ≤
      4 * (univ.filter fun x => (t.run x != f x) = true).card * 2 ^ W := by
  apply hd.error _ t small
  have h := guard_bound H B s a pins width
  have hp : ((univ : Finset J).biUnion (fun j => (univ : Finset (Input I)).filter (H j))) =
      (univ.filter fun x => f x = true) := by
    ext x
    simp [hf]
  rw [hp] at h
  have he := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Input I))) (fun x => f x = true)
  simp only [Finset.card_univ, Bool.not_eq_true] at he
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := B))
  linarith only [h, Nat.mul_le_mul_right (Fintype.card (Input I)) rarity, congrArg (fun z => z * 2 ^ B) he]


/-- Every positive input has a positive certificate of width at most W. -/
def LocalOnes (f : Input I → Bool) (W : ℕ) : Prop :=
  ∀ y, f y = true → ∃ S : Finset I, S.card ≤ W ∧
    ∀ z, Agrees S z y → f z = true

/-- This is an occurrence on a reachable path of the given hypothesis.
The witness fixes distinct tests only, with the values at x. -/
def Exposes (t : Tree I) (f : Input I → Bool) (D : ℕ) : Prop :=
  ∃ x, t.run x = false ∧ (t.tested x).card ≤ D ∧
    ∀ y, Agrees (t.tested x) y x → f y = false

/-- Extraction uses no condition on unvisited branches. -/
theorem shallow_certificate {f : Input I → Bool} {D W : ℕ}
    (pos : LocalOnes f W)
    (zeros : Fintype.card (Input I) ≤ 2 * (univ.filter fun x => f x = false).card)
    (t : Tree I) (small : 4 * t.leaves ≤ 2^D)
    (good : 4 * (univ.filter fun x => (t.run x != f x) = true).card * 2^W <
      Fintype.card (Input I)) : Exposes t f D := by
  by_contra failure
  apply (Nat.not_le_of_gt good) (Contact.error zeros small ?_)
  intro x _ zero cap
  rw [empty_union] at cap ⊢
  have some : ∃ y, Agrees (t.tested x) y x ∧ f y = true := by
    by_contra! none
    exact failure ⟨x, zero, cap, fun y hy => by simpa using none y hy⟩
  obtain ⟨y, agree, hit⟩ := some
  obtain ⟨S, hs, force⟩ := pos y hit
  exact ⟨S, hs, y, agree, force⟩

omit [Fintype I] in
theorem DenseOne.reject {f : Input I → Bool} {D W : ℕ}
    (hd : DenseOne f D W) (t : Tree I) : ¬Exposes t f D := by
  rintro ⟨x, _, hs, bad⟩
  obtain ⟨S, _, y, hy, hits⟩ := hd _ hs x
  exact Bool.noConfusion ((bad y hy).symm.trans (hits y (fun _ _ => rfl)))

end UniformBarrier
