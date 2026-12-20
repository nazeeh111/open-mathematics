import Direct.Prime

/-! A prefix bound across both labels and all widths at once. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

variable {I J : Type} [DecidableEq I] {f : Fn I}
  {P : J → Finset I} {x : J → Input I} {A : Finset J}
  {a w : ℕ}

def Distinct (A : Finset J) (P : J → Finset I) (x : J → Input I) :=
  ∀ j ∈ A, ∀ l ∈ A, P j = P l → Agrees (P j) (x j) (x l) → j = l

def child (A : Finset J) (P : J → Finset I) (x : J → Input I) (z : I × Bool) :=
  A.filter fun j => z.1 ∈ P j ∧ x j z.1 = z.2

theorem Distinct.sub (h : Distinct A P x) (z : I × Bool) :
    Distinct (child A P x z) (fun j => (P j).erase z.1) x := by
  intro j hj l hl eq agree
  obtain ⟨aj,ij,bj⟩ := mem_filter.mp hj
  obtain ⟨al,il,bl⟩ := mem_filter.mp hl
  have both := congrArg (insert z.1) eq
  rw [insert_erase ij,insert_erase il] at both
  apply h j aj l al both
  intro p hp
  by_cases e : p = z.1
  · exact e.symm ▸ (bj.trans bl.symm)
  exact agree p (mem_erase.mpr ⟨e,hp⟩)

omit [DecidableEq I] in
theorem one (h : Distinct A P x) (p : ∀ j ∈ A, Prime f (P j) (x j)) (flat : Flat f) :
    A.card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj l hl
  have e := (p j hj).empty flat
  exact h j hj l hl (e.trans ((p l hl).empty flat).symm) (by simp [Agrees,e])

theorem grouped (C : Finset (I × Bool)) (pay : J → ℕ)
    (cover : ∀ j ∈ A, ∃ z ∈ C, z.1 ∈ P j ∧ x j z.1 = z.2) :
    ∑ j ∈ A, pay j ≤ ∑ z ∈ C, ∑ j ∈ child A P x z, pay j := by
  let price := fun j (z : I × Bool) => if z.1 ∈ P j ∧ x j z.1 = z.2 then pay j else 0
  calc
    _ ≤ ∑ j ∈ A, ∑ z ∈ C, price j z := by
      apply sum_le_sum
      intro j hj
      obtain ⟨z,hz,val⟩ := cover j hj
      have h := single_le_sum (f := price j) (fun _ _ => Nat.zero_le _) hz
      simpa only [price,if_pos val] using h
    _ = _ := by
      rw [sum_comm]
      simp only [child,sum_filter,price]

variable [Fintype I]

theorem kraft (low : Low a f) (h : Distinct A P x) (p : ∀ j ∈ A, Prime f (P j) (x j))
    (width : ∀ j ∈ A, (P j).card ≤ w) :
    (∑ j ∈ A, (2*a)^(w-(P j).card)) ≤ (2*a)^w := by
  induction w generalizing f A P with
  | zero =>
    have small : A.card ≤ 1 := by
      apply card_le_one.mpr
      intro j hj l hl
      have empty : ∀ t ∈ A, P t = ∅ := fun t ht => card_eq_zero.mp (Nat.eq_zero_of_le_zero (width t ht))
      exact h j hj l hl ((empty j hj).trans (empty l hl).symm) (by simp [Agrees,empty j hj])
    simpa using small
  | succ w ih =>
    by_cases flat : Flat f
    · have info : ∀ j ∈ A, (P j).card = 0 :=
        fun j hj => card_eq_zero.mpr ((p j hj).empty flat)
      refine le_trans (sum_congr rfl (fun j hj => by rw [info j hj,Nat.sub_zero] :
          ∀ j ∈ A, (2*a)^(w+1-(P j).card) = (2*a)^(w+1))).le ?_
      rw [sum_const,nsmul_eq_mul]
      simpa only [one_mul] using Nat.mul_le_mul_right ((2*a)^(w+1)) (one h p flat)
    obtain ⟨S,cap,all⟩ := crossing low flat
    let C := S ×ˢ (univ : Finset Bool)
    have sz : C.card ≤ 2*a := by
      rw [show C = S ×ˢ univ from rfl,card_product,card_univ,Fintype.card_bool,mul_comm]
      exact Nat.mul_le_mul_left _ cap
    let pay := fun j => (2*a)^(w+1-(P j).card)
    have charged : ∀ j ∈ A, ∃ z ∈ C, z.1 ∈ P j ∧ x j z.1 = z.2 := by
      intro j hj
      obtain ⟨i,mem,hij⟩ := (p j hj).1.hit all
      exact ⟨(i,x j i),mem_product.mpr ⟨mem,mem_univ _⟩,hij,rfl⟩
    have unit : ∀ z ∈ C, ∑ j ∈ child A P x z, pay j ≤ (2*a)^w := by
      intro z _
      let B := child A P x z
      let R := fun j => (P j).erase z.1
      have q : ∀ j ∈ B, Prime (step f z.1 z.2) (R j) (x j) := by
        intro j hj
        obtain ⟨mem,lit,val⟩ := mem_filter.mp hj
        exact (p j mem).down lit val
      have e : ∀ j ∈ B, (P j).card = (R j).card + 1 :=
        fun _ hj => (card_erase_add_one (mem_filter.mp hj).2.1).symm
      have b : ∀ j ∈ B, (R j).card ≤ w := by
        intro j hj
        have u := width j (mem_filter.mp hj).1
        rw [e j hj] at u
        omega
      refine le_trans ?_ (ih (step_low low) (h.sub z) q b)
      apply sum_le_sum
      intro j hj
      unfold pay
      rw [e j hj,Nat.add_sub_add_right]
    have out := (grouped C pay charged).trans (sum_le_sum unit)
    rw [sum_const,nsmul_eq_mul] at out
    exact out.trans ((Nat.mul_le_mul_right _ sz).trans_eq (pow_succ' _ _).symm)

theorem count (pos : 0 < a) (low : Low a f) (h : Distinct A P x)
    (p : ∀ j ∈ A, Prime f (P j) (x j)) (width : ∀ j ∈ A, (P j).card ≤ w) :
    A.card ≤ (2*a)^w := by
  refine le_trans ?_ (kraft low h p width)
  simpa using (sum_le_sum (s := A) (f := fun _ => 1)
    (g := fun j => (2*a)^(w-(P j).card)) (fun _ _ => Nat.pow_pos (Nat.mul_pos (by decide) pos)))

end Direct.Primes
