import Direct.Counting
import Direct.Clauses

/-! Binary erasure recovery. A random linear map has constant relative
distance at constant rate. The second lemma converts injectivity for
one desired bit into a single support independent of the message. -/

open Finset
open scoped Classical BigOperators

namespace Direct.Coding

variable {b : ℕ}

abbrev Word (b : ℕ) := Fin b → Bit

def dot (v x : Word b) : Bit := ∑ j, v j * x j

theorem add_dot (v y x : Word b) : dot (v+y) x = dot v x + dot y x := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]

theorem dot_add (v x y : Word b) : dot v (x+y) = dot v x + dot v y := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

def ones (x : Word b) : Finset (Word b) := univ.filter fun v => dot v x ≠ 0

theorem half_ones {x : Word b} (hx : x ≠ 0) :
    Fintype.card (Word b) ≤ (ones x).card * 2 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  let e : Word b := fun i => if j = i then 1 else 0
  have mark : dot e x = x j := by simp [dot,e,ite_mul]
  have pair : (ones x)ᶜ.card ≤ (ones x).card := by
    apply card_le_card_of_injOn (fun v => v+e)
    · intro v hv
      have h : dot v x = 0 := by simpa [ones] using hv
      exact mem_filter.mpr ⟨mem_univ _,by rw [add_dot,h,zero_add,mark]; exact hj⟩
    exact fun _ _ _ _ eq => add_right_cancel eq
  have := card_compl_add_card (ones x)
  omega

/-- At most 2a - 1 erased bits per 16a-bit symbol preserve the data.
Allow a smaller b-bit message inside a longer, power-of-two inner block. -/
theorem inner_exists {a : ℕ} (room : b < 2*a) :
    ∃ M : Fin (16*a) → Word b, ∀ x, x ≠ 0 →
      2*a ≤ (univ.filter fun i => dot (M i) x ≠ 0).card := by
  let fail := fun x : Word b => univ.filter fun M : Fin (16*a) → Word b =>
    x ≠ 0 ∧ (univ.filter fun i => dot (M i) x ≠ 0).card < 2*a
  by_contra! no
  have each : ∀ x, 2^(2*a) * (fail x).card ≤ 1 * Fintype.card (Fin (16*a) → Word b) := by
    intro x
    by_cases hx : x = 0
    · simp [fail,hx]
    rw [one_mul]
    apply Count.density (Equiv.refl _) (ones x) _ Fintype.card_pos (half_ones hx)
    · rw [Fintype.card_fin]
    intro M hm
    simpa only [ones,Equiv.refl_apply,mem_filter,mem_univ,true_and] using
      (mem_filter.mp hm).2.2
  have cost : 2 * Fintype.card (Word b) * 1 ≤ 2^(2*a) := by
    simp only [mul_one,Word,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card]
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) room
  have total := Count.union_bound univ fail (fun M _ => by
    obtain ⟨x,hx,low⟩ := no M
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx,low⟩⟩)
    (Nat.pow_pos (by decide : 0 < 2)) cost each
  rw [card_univ] at total
  have := Fintype.card_pos (α := Fin (16*a) → Word b)
  omega

/-- Linear local implication over two elements, by eliminating one
query from the support at a time. No linear form or rank assumption. -/
theorem support_of_kernel {X I : Type} [Add X] (code : X → I → Bit)
    (add : ∀ x y i, code (x+y) i = code x i + code y i)
    (S : Finset I) (f : X → Bit) (lin : ∀ x y, f (x+y) = f x + f y)
    (zero : ∀ x, (∀ i ∈ S, code x i = 0) → f x = 0) :
    ∃ R ⊆ S, ∀ x, f x = ∑ i ∈ R, code x i := by
  have unit : ∀ a : Bit, a ≠ 0 → a = 1 := by decide
  have double : ∀ a b : Bit, a + b + b = a := by decide
  induction S using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨∅,Subset.rfl,fun x => by rw [sum_empty]; exact zero x (by simp)⟩
  | @insert i S fresh ih =>
    by_cases old : ∀ x, (∀ j ∈ S, code x j = 0) → f x = 0
    · obtain ⟨R,hR,ok⟩ := ih f lin old
      exact ⟨R,hR.trans (subset_insert _ _),ok⟩
    push_neg at old
    obtain ⟨y,hy,fy⟩ := old
    have cy : code y i = 1 := unit _ (fun h => fy (zero y (by simpa [h] using hy)))
    let g := fun x => f x + code x i
    have glin : ∀ x z, g (x+z) = g x + g z := by
      intro x z
      simp only [g,lin,add]
      ac_rfl
    have gz : ∀ x, (∀ j ∈ S, code x j = 0) → g x = 0 := by
      intro x hx
      by_cases ci : code x i = 0
      · have : f x = 0 := zero x (by simpa [ci] using hx)
        simp [g,this,ci]
      have both := zero (x+y) (by
        intro j hj
        rw [add]
        rcases mem_insert.mp hj with rfl|hj
        · rw [cy,unit _ ci]; decide
        simp only [hx j hj,hy j hj,add_zero])
      rw [lin,unit _ fy] at both
      simpa only [g,unit _ ci] using both
    obtain ⟨R,hR,ok⟩ := ih g glin gz
    refine ⟨insert i R, insert_subset_insert i hR,fun x => ?_⟩
    rw [sum_insert (fun h => fresh (hR h)),← ok,add_comm (code x i)]
    exact (double (f x) (code x i)).symm

end Direct.Coding
