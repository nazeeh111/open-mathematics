import Direct.NormalForm
import Direct.Public

/-!
Coordinates of the public pointer construction. Reindexing and padding
are part of the target. We require no search over strings of dummy bits.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Normal
variable {I X : Type} {n : ℕ}

def select (e : Padded I X ≃ Fin n) := e (.inr none)
def loc (e : Padded I X ≃ Fin n) (i : I) := e (.inl i)
def raw (e : Padded I X ≃ Fin n) (x : Input (Fin n)) (i : I) := x (loc e i)

theorem loc_inj (e : Padded I X ≃ Fin n) : Function.Injective (loc e) :=
  fun _ _ h => Sum.inl.inj (e.injective h)

variable [Fintype I]

def pins (e : Padded I X ≃ Fin n) (t : Box (Fin n)) :=
  univ.filter fun i => loc e i ∈ t.keys

theorem pin_count (e : Padded I X ≃ Fin n) (t : Box (Fin n)) :
    (pins e t).card ≤ t.keys.card := by
  have sub : (pins e t).image (loc e) ⊆ t.keys := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  rw [← card_image_of_injective _ (loc_inj e)]
  exact card_le_card sub

theorem realize_box (e : Padded I X ≃ Fin n) (t : Box (Fin n))
    {x : Input (Fin n)} (on : t.holds x)
    {a : Input I} (same : Agrees (pins e t) a (raw e t.value)) :
    ∃ y, t.holds y ∧ y (select e) = x (select e) ∧ raw e y = a := by
  let b : Padded I X → Bool := Sum.elim a (fun i => x (e (.inr i)))
  let y := fun p => b (e.symm p)
  have yb : ∀ k, y (e k) = b k := fun k => by simp [y]
  refine ⟨y,?_,yb (.inr none),funext fun i => yb (.inl i)⟩
  intro j hj
  obtain ⟨k,rfl⟩ := e.surjective j
  rw [yb]
  cases k with
  | inl i => exact same i (mem_filter.mpr ⟨mem_univ _,hj⟩)
  | inr i => exact on _ hj

variable [DecidableEq I] [DecidableEq X] [Fintype X]

theorem slice_mass (e : Padded I X ≃ Fin n) (f : Input I → Bool) (s : Bool)
    (enough : Fintype.card (Input I) ≤ 2*(univ.filter fun x => f x = false).card) :
    Fintype.card (Input (Fin n)) ≤ 4 *
      (univ.filter fun x => x (select e) = s ∧ f (raw e x) = false).card := by
  let Z := univ.filter fun x => f x = false
  let C := univ.filter fun x => x (select e) = s ∧ f (raw e x) = false
  let build := fun (p : Input X × Z) => (reindex e).symm (extendInput s p.1 p.2.val)
  have right : ∀ p, reindex e (build p) = extendInput s p.1 p.2.val :=
    fun _ => (reindex e).apply_symm_apply _
  have good : ∀ p, build p ∈ C := by
    intro p
    have rawEq : raw e (build p) = p.2.val :=
      funext fun i => congrFun (right p) (.inl i)
    exact mem_filter.mpr ⟨mem_univ _,congrFun (right p) (.inr none),
      by rw [rawEq]; exact (mem_filter.mp p.2.property).2⟩
  let g := fun p => (⟨build p,good p⟩ : C)
  have inj : Function.Injective g := by
    intro a b h
    have eq : extendInput s a.1 a.2.val = extendInput s b.1 b.2.val :=
      (right a).symm.trans ((congrArg (reindex e) (congrArg Subtype.val h)).trans (right b))
    exact Prod.ext (funext fun i => congrFun eq (.inr (some i)))
      (Subtype.ext (funext fun i => congrFun eq (.inl i)))
  have size := Fintype.card_le_of_injective g inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at size
  rw [Fintype.card_congr (reindex e),← Fintype.card_congr (paddedEquiv I X),
    Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  change 2*Fintype.card (Input X)*Fintype.card (Input I) ≤ 4*C.card
  have low : Fintype.card (Input I) ≤ 2*Z.card := enough
  linarith only [size,Nat.mul_le_mul_left (Fintype.card (Input X)) low]

omit [DecidableEq I] [DecidableEq X] [Fintype X] [Fintype I] in
/-- Any bound on the width of a DNF gives a one-sided sensitivity
bound after reindexing, independent of how many terms overlap. -/
theorem bit_bound (e : Padded I X ≃ Fin n) (f : Input I → Bool)
    {W : ℕ} (width : ∀ x, f x = true → ∃ S : Finset I, S.card ≤ W ∧
      ∀ y, Agrees S y x → f y = true) (y : Input (Fin n)) (fy : f (raw e y) = true) :
    (sensitive (fun x => f (raw e x)) y).card ≤ W := by
  obtain ⟨S,small,cert⟩ := width _ fy
  refine le_trans (bound (S := S.image (loc e)) ?_) (card_image_le.trans small)
  intro x a
  exact (cert (raw e x) (fun i hi => a _ (mem_image.mpr ⟨i,hi,rfl⟩))).trans fy.symm

end Direct.Normal
