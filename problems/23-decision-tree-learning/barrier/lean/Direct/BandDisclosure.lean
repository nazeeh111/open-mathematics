import Direct.BandCounting

/-! Joint control over disjoint unrevealed parts of the same raw transcript. No distribution is assumed on previous disclosures. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

namespace Disclosure
variable {I J : Type} [DecidableEq I] [Fintype I]

def reroll (A : Finset I) (x y : Input I) : Input I := fun i => if i ∈ A then y i else x i

def Free (C : Finset (Input I)) (A : Finset I) :=
  ∀ x ∈ C, ∀ y, reroll A x y ∈ C

def depends (E : Input I → Prop) (A : Finset I) :=
  ∀ x y, Agrees A x y → E x → E y

variable {C : Finset (Input I)} {A : Finset I} {R : ℕ}

omit [Fintype I] in
theorem resets (A : Finset I) (x y : Input I) :
    reroll A (reroll A x y) (reroll A y x) = x := by
  funext i
  by_cases h : i ∈ A <;> simp [reroll,h]

/-- Fresh answers on the unrevealed coordinates leave a stopped history unchanged.
A pointwise probability estimate transfers to the whole history cell. -/
theorem local_count (E : Input I → Prop) (fr : Free C A)
    (p : ∀ x ∈ C, R*(univ.filter fun y => E (reroll A x y)).card ≤
      4*Fintype.card (Input I)) :
    R*(C.filter E).card ≤ 4*C.card := by
  let F : Input I × Input I → Input I × Input I :=
    fun z => (reroll A z.1 z.2,reroll A z.2 z.1)
  let D := (C ×ˢ univ).filter fun z : Input I × Input I => E (reroll A z.1 z.2)
  have inv : Function.Involutive F := fun z => Prod.ext (resets A _ _) (resets A _ _)
  have m : ((C.filter E) ×ˢ (univ : Finset (Input I))).card ≤ D.card := by
    apply card_le_card_of_injOn F _ inv.injective.injOn
    intro z hz
    obtain ⟨a,_⟩ := mem_product.mp hz
    obtain ⟨x,e⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_product.mpr ⟨fr z.1 x z.2,mem_univ _⟩,by simpa only [F,resets] using e⟩
  rw [card_product,card_univ] at m
  have n : D.card = ∑ x ∈ C, (univ.filter fun y => E (reroll A x y)).card := by
    simp only [D,card_filter,sum_product]
  have a := sum_le_sum p
  rw [← mul_sum,← n,sum_const,nsmul_eq_mul] at a
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Input I))
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left R m).trans (a.trans (le_of_eq (by norm_cast; ring)))

variable {Q : J → Finset I} {E : J → Input I → Prop}

omit [Fintype I] in
theorem stable (S : Finset J) (fr : Free C A)
    (support : ∀ i ∈ S, depends (E i) (Q i))
    (sep : ∀ i ∈ S, Disjoint A (Q i)) :
    Free (C.filter fun x => ∀ i ∈ S, E i x) A := by
  intro x hx y
  obtain ⟨m,yes⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨fr _ m _,?_⟩
  intro i hi
  apply support i hi x _ _ (yes i hi)
  intro k hk
  simp [reroll,disjoint_right.mp (sep i hi) hk]

theorem all_hit (S : Finset J)
    (sep : ∀ j ∈ S, ∀ i ∈ S, j ≠ i → Disjoint (Q j) (Q i))
    (support : ∀ i ∈ S, depends (E i) (Q i))
    (fr : ∀ i ∈ S, Free C (Q i))
    (p : ∀ i ∈ S, ∀ x ∈ C, R*(univ.filter fun y => E i (reroll (Q i) x y)).card ≤
      4*Fintype.card (Input I)) :
    R^S.card*(C.filter fun x => ∀ i ∈ S, E i x).card ≤ 4^S.card*C.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have sub := subset_insert i S
    have mem := mem_insert_self i S
    have b := ih (fun j hj k hk => sep j (sub hj) k (sub hk))
      (fun j hj => support j (sub hj)) (fun j hj => fr j (sub hj)) (fun j hj => p j (sub hj))
    let B := C.filter fun x => ∀ j ∈ S, E j x
    have r : Free B (Q i) := stable S (fr _ mem) (fun j hj => support j (sub hj))
      (fun j hj => sep i mem j (sub hj) (fun e => hi (e.symm ▸ hj)))
    have a := local_count (E i) r (R := R) (fun x hx => p i mem x (mem_filter.mp hx).1)
    have e : (C.filter fun x => ∀ j ∈ insert i S, E j x) = B.filter (E i) := by
      ext x
      simp [B,and_left_comm,and_comm,and_assoc]
    rw [e,card_insert_of_not_mem hi,pow_succ,pow_succ]
    change R^S.card*B.card ≤ _ at b
    calc
      _ = R^S.card * (R * (B.filter (E i)).card) := by ring
      _ ≤ R^S.card * (4*B.card) := Nat.mul_le_mul_left _ a
      _ = 4*(R^S.card*B.card) := by ring
      _ ≤ 4*(4^S.card*C.card) := Nat.mul_le_mul_left _ b
      _ = _ := by ring

/-- Crossing witness groups are fixed before disclosure. This is a
finite union over subsets of controllers and has no count of paths. -/
theorem many_hit (S : Finset J)
    (sep : ∀ j ∈ S, ∀ i ∈ S, j ≠ i → Disjoint (Q j) (Q i))
    (support : ∀ i ∈ S, depends (E i) (Q i))
    (fr : ∀ i ∈ S, Free C (Q i))
    (p : ∀ i ∈ S, ∀ x ∈ C, R*(univ.filter fun y => E i (reroll (Q i) x y)).card ≤
      4*Fintype.card (Input I)) (k : ℕ) :
    R^k*(C.filter fun x => k ≤ (S.filter fun i => E i x).card).card ≤
      2^S.card*4^k*C.card := by
  classical
  let W := S.powersetCard k
  let H (U : Finset J) := C.filter fun x => ∀ i ∈ U, E i x
  have sub : (C.filter fun x => k ≤ (S.filter fun i => E i x).card) ⊆ W.biUnion H := by
    intro x hx
    obtain ⟨m,b⟩ := mem_filter.mp hx
    obtain ⟨U,d,a⟩ := exists_subset_card_eq b
    exact mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨d.trans (filter_subset _ _),a⟩,
      mem_filter.mpr ⟨m,fun _ h => (mem_filter.mp (d h)).2⟩⟩
  have each (U : Finset J) (u : U ∈ W) : R^k*(H U).card ≤ 4^k*C.card := by
    obtain ⟨v,l⟩ := mem_powersetCard.mp u
    rw [← l]
    exact all_hit U (fun j a i b => sep _ (v a) _ (v b))
      (fun j a => support _ (v a)) (fun j a => fr _ (v a)) (fun j a => p _ (v a))
  have wc : W.card ≤ 2^S.card := by
    rw [← card_powerset]
    exact card_le_card fun _ x => mem_powerset.mpr (mem_powersetCard.mp x).1
  have n := sum_le_sum each
  rw [← mul_sum,sum_const,nsmul_eq_mul] at n
  rw [mul_assoc (2^S.card)]
  exact (Nat.mul_le_mul_left (R^k) ((card_le_card sub).trans card_biUnion_le)).trans
    (n.trans (Nat.mul_le_mul_right _ wc))

end Disclosure

end Direct.Band
