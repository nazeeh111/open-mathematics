import Direct.Triangular
import Mathlib.Data.Nat.Log

/-! Counting all hidden classes by literal indices. A term has at most
w literals, and disjointness allows at most 2^w occupied slots. -/

open UniformBarrier Finset
open scoped Classical
noncomputable section
namespace Direct.Oracle

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {P : J → Finset I} {v : J → Input I} {f : Fn I} {w : ℕ}

omit [DecidableEq I] in
theorem slots (h : Formula w f P v) : Fintype.card J ≤ 2^w := by
  classical
  let A (j : J) := univ.filter fun x => truth P v j x
  have lo : ∀ j, Fintype.card (Input I) ≤ (A j).card * 2^w := by
    intro j
    have each := refill_bound (univ : Finset (Input I)) (A j) (P j) (v j)
    rw [← card_univ]
    refine (each ?_).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (h.1 j)))
    intro x _
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => by simp [overwrite,hi]⟩
  have disj : (univ : Finset J).toSet.PairwiseDisjoint A := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    exact fun x ha hb => ne (h.2.1 x a b (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have total := sum_le_sum (s := univ) (fun j _ => lo j)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,← sum_mul,
    ← card_biUnion disj] at total
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Input I))
  rw [mul_comm (2^w)]
  exact total.trans (Nat.mul_le_mul_right _ (card_le_univ _))

def fill {X Y Z : Type} (e : X ↪ Y) (g : X → Z) (y : Y) : Option Z :=
  if h : ∃ x, e x = y then some (g h.choose) else none

theorem fill_in {X Y Z : Type} (e : X ↪ Y) (g : X → Z) (x : X) :
    fill e g (e x) = some (g x) := by
  rw [fill,dif_pos (show ∃ z, e z = e x from ⟨x,rfl⟩)]
  have h : ∃ z, e z = e x := ⟨x,rfl⟩
  exact congrArg (fun u => some (g u)) (e.injective h.choose_spec)

theorem filled {X Y Z : Type} (e : X ↪ Y) (g : X → Z) {y : Y} {z : Z}
    (eq : fill e g y = some z) : ∃ x, z = g x := by
  rw [fill] at eq
  split at eq
  next h => exact ⟨_,(Option.some.inj eq).symm⟩
  contradiction

abbrev Box (I : Type) (w : ℕ) := Fin w → Option (I × Bool)
abbrev Name (I : Type) (w : ℕ) := Fin (2^w) → Option (Box I w)

def matchesBox (a : Box I w) (x : Input I) : Prop :=
  ∀ t i b, a t = some (i,b) → x i = b

def describes (c : Name I w) (x : Input I) : Prop :=
  ∃ j a, c j = some a ∧ matchesBox a x

omit [DecidableEq I] [Fintype I] in
theorem box_code (S : Finset I) (word : Input I) (size : S.card ≤ w) :
    ∃ a : Box I w, ∀ x, matchesBox a x ↔ Agrees S x word := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin w) by simpa using size)
  let g : S → I × Bool := fun i => (i.val, word i.val)
  refine ⟨fill e g, fun x => ⟨?_,?_⟩⟩
  · intro h i hi
    exact h _ _ _ (fill_in e g ⟨i,hi⟩)
  · intro h t i b ht
    obtain ⟨z,eq⟩ := filled e g ht
    change (i,b) = (z.val, word z.val) at eq
    simp only [Prod.mk.injEq] at eq
    rw [eq.1,eq.2]
    exact h _ z.property

omit [DecidableEq I] in
theorem name_exists (h : Narrow w f) :
    ∃ c : Name I w, ∀ x, describes c x ↔ f x = true := by
  obtain ⟨A,fa,S,y,form⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin (2^w)) by simpa using slots form)
  choose code ok using fun i => box_code (S i) (y i) (form.1 i)
  refine ⟨fill e code, fun x => ?_⟩
  rw [form.2.2]
  constructor
  · rintro ⟨j,a,ha,hx⟩
    obtain ⟨i,rfl⟩ := filled e code ha
    exact ⟨i,(ok i x).mp hx⟩
  · rintro ⟨i,hx⟩
    exact ⟨e i,code i,fill_in e code i,(ok i x).mpr hx⟩

def bits (n w : ℕ) := (1+(Nat.log 2 (2*n+1)+1)*w)*2^w

omit [DecidableEq I] in
theorem name_bound (I : Type) [Fintype I] (w : ℕ) :
    Fintype.card (Name I w) ≤ 2^bits (Fintype.card I) w := by
  let n := Fintype.card I
  let l := Nat.log 2 (2*n+1)+1
  have pow : 2*n+1 ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*n+1)).le
  have a : (2*n+1)^w ≤ 2^(l*w) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left pow w
  have base : (2*n+1)^w + 1 ≤ 2^(1+l*w) := by
    rw [pow_add,pow_one]
    have pos : 0 < 2^(l*w) := Nat.pow_pos (by decide)
    omega
  simp only [Name,Box,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  rw [bits,pow_mul]
  simpa only [n,l,mul_comm (Fintype.card I) 2] using Nat.pow_le_pow_left base (2^w)

abbrev Class (I : Type) (w : ℕ) := {f : Fn I // Narrow w f}

omit [DecidableEq I] in
theorem class_bound (I : Type) [Fintype I] (w : ℕ) [Fintype (Class I w)] :
    Fintype.card (Class I w) ≤ 2^bits (Fintype.card I) w := by
  choose code eq using fun f : Class I w => name_exists f.property
  have inj : Function.Injective code := by
    intro f g same
    apply Subtype.ext
    funext x
    have h := eq f x
    rw [same,eq] at h
    exact Bool.eq_iff_iff.mpr h.symm
  exact (Fintype.card_le_of_injective code inj).trans (name_bound I w)

end Direct.Oracle
