import Direct.DenseBits

/-! Cardinalities of independent binary products. All probabilities in
the window argument have the cardinality of the input cube as denominator. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Windows

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J]

def mass (P : X → Prop) := (univ.filter P).card
def Rare (P : X → Prop) (d : ℕ) := 2^d * mass P ≤ Fintype.card X

theorem mass_eq (P : X → Prop) [DecidablePred P] : mass P = (univ.filter P).card := by
  unfold mass
  apply congrArg Finset.card
  ext x
  simp only [mem_filter]

theorem lower_mass {P Q : X → Prop} (sub : ∀ x, P x → Q x) : mass P ≤ mass Q :=
  card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _,sub x (mem_filter.mp hx).2⟩)

theorem plus_mass (P Q : X → Prop) : mass (fun x => P x ∨ Q x) ≤ mass P + mass Q := by
  have eq : (univ.filter fun x => P x ∨ Q x) = univ.filter P ∪ univ.filter Q := by
    ext x; simp
  rw [mass_eq (fun x => P x ∨ Q x),eq]
  exact card_union_le _ _

theorem split_mass (P : X → Prop) : mass P + mass (fun x => ¬P x) = Fintype.card X := by
  unfold mass
  rw [filter_card_add_filter_neg_card_eq_card,card_univ]

theorem plus_eq {P Q : X → Prop} (sep : ∀ x, P x → Q x → False) :
    mass (fun x => P x ∨ Q x) = mass P + mass Q := by
  have eq : (univ.filter fun x => P x ∨ Q x) = univ.filter P ∪ univ.filter Q := by
    ext x; simp
  rw [mass_eq (fun x => P x ∨ Q x),eq]
  apply card_union_of_disjoint
  exact disjoint_left.mpr (fun x hx hy => sep x (mem_filter.mp hx).2 (mem_filter.mp hy).2)

theorem Rare.weaken {P Q : X → Prop} {d e : ℕ} (h : Rare P d) (le : e ≤ d)
    (sub : ∀ x, Q x → P x) : Rare Q e :=
  (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) (lower_mass sub)).trans h

theorem Rare.union {P Q : X → Prop} {d : ℕ} (p : Rare P (d+1)) (q : Rare Q (d+1)) :
    Rare (fun x => P x ∨ Q x) d := by
  refine le_trans (Nat.mul_le_mul_left _ (plus_mass P Q)) ?_
  unfold Rare at p q
  rw [pow_succ] at p q
  linarith only [p,q]

theorem Rare.any {P : X → Prop} (F : J → X → Prop)
    (covers : ∀ x, P x → ∃ j, F j x) {d c : ℕ}
    (cap : Fintype.card J ≤ 2^c) (each : ∀ j, Rare (F j) (d+c)) : Rare P d := by
  refine Count.union_bound _ (fun j => univ.filter (F j)) (A := 2^(d+c)) (B := 1) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨j,hj⟩ := covers x (mem_filter.mp hx).2
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  · positivity
  · rw [mul_one,pow_add]
    exact Nat.mul_le_mul_left _ cap
  intro j
  rw [one_mul]
  exact each j

def left (x : Input (X ⊕ Y)) (i : X) := x (.inl i)
def right (x : Input (X ⊕ Y)) (i : Y) := x (.inr i)

theorem cube_prod (X Y : Type) [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] :
    Fintype.card (Input (X ⊕ Y)) = Fintype.card (Input X) * Fintype.card (Input Y) := by
  simp [Input,Fintype.card_fun,pow_add]

variable [DecidableEq X] [DecidableEq Y]

theorem mass_prod (P : Input X → Prop) (Q : Input Y → Prop) :
    mass (fun x : Input (X ⊕ Y) => P (left x) ∧ Q (right x)) = mass P * mass Q := by
  rw [mass_eq (fun x : Input (X ⊕ Y) => P (left x) ∧ Q (right x)),mass_eq P,mass_eq Q,← card_product]
  apply card_bij (fun x _ => (left x,right x))
  · intro x hx
    obtain ⟨_,hp,hq⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  · intro x _ z _ eq
    funext i
    cases i with
    | inl i => exact congrFun (Prod.mk.inj eq).1 i
    | inr i => exact congrFun (Prod.mk.inj eq).2 i
  · rintro ⟨a,b⟩ h
    obtain ⟨u,v⟩ := mem_product.mp h
    exact ⟨Sum.elim a b,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2,
      (mem_filter.mp v).2⟩,rfl⟩

theorem Rare.pair {P : Input X → Prop} {Q : Input Y → Prop} {d e : ℕ}
    (a : Rare P d) (b : Rare Q e) :
    Rare (fun x : Input (X ⊕ Y) => P (left x) ∧ Q (right x)) (d+e) := by
  unfold Rare
  rw [mass_prod,pow_add,cube_prod,mul_mul_mul_comm]
  exact Nat.mul_le_mul a b

theorem Rare.lift {P : Input X → Prop} {d : ℕ} (a : Rare P d) (Y : Type) [DecidableEq Y] [Fintype Y] :
    Rare (fun x : Input (X ⊕ Y) => P (left x)) d := by
  have full : Rare (fun _ : Input Y => True) 0 := by simp [Rare,mass]
  exact (a.pair full).weaken le_rfl (fun _ h => ⟨h,trivial⟩)

end Direct.Windows
