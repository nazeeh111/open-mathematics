import Direct.Slots

/-!
A deterministic construction of the short permutations. At each rank
choose a position meeting at least half the remaining weight. Integer
scores use zero-based ranks; the common factor 2^n clears denominators.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Rankings
open Slots

set_option maxHeartbeats 1800000
variable {A : Type} [DecidableEq A] {m : ℕ}

def price (n t : ℕ) := 3^t * 2^(n-t)

theorem step_price (n t : ℕ) : price (n+1) (t+1) = 3*price n t := by
  simp only [price,Nat.succ_sub_succ,pow_succ]
  ring

/-- Choose the next position by maximizing the weight it meets. -/
theorem heavy (U : Finset A) (nonempty : U.Nonempty) (size : U.card ≤ m+m)
    (H : Finset (Finset A)) (w : Finset A → ℕ)
    (valid : ∀ S ∈ H, S ⊆ U ∧ S.card = m) :
    ∃ x ∈ U, 2 * (∑ S ∈ H.filter (fun S => x ∉ S), w S) ≤ ∑ S ∈ H, w S := by
  let loss := fun x => ∑ S ∈ H.filter (fun S => x ∉ S), w S
  have total : (∑ x ∈ U, 2 * loss x) ≤ ∑ _x ∈ U, ∑ S ∈ H, w S := by
    simp only [loss,sum_filter,mul_sum]
    rw [sum_comm, sum_comm (s := U) (t := H) (f := fun _ S => w S)]
    apply sum_le_sum
    intro S hS
    obtain ⟨sub,sz⟩ := valid S hS
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    have filt : U.filter (fun x => x ∉ S) = U \ S := by ext; simp
    rw [filt, sum_const, sum_const, card_sdiff sub]
    simp only [nsmul_eq_mul,Nat.cast_id,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  by_contra! no
  have worse : (∑ _x ∈ U, ∑ S ∈ H, w S) < ∑ x ∈ U, 2*loss x :=
    sum_lt_sum_of_nonempty nonempty (fun x hx => no x hx)
  exact (not_lt_of_ge total) worse

/-- A ranking of U and one witnessed rank in each remaining half-set.
The witness need not be the first hit, which can only improve the bound. -/
theorem order (U : Finset A) (size : U.card ≤ m+m)
    (pos : 0 < m) (H : Finset (Finset A)) (w : Finset A → ℕ)
    (valid : ∀ S ∈ H, S ⊆ U ∧ S.card = m) :
    ∃ (f : A → ℕ) (t : Finset A → ℕ),
      (∀ x ∈ U, f x < U.card) ∧ Set.InjOn f U ∧
      (∀ S ∈ H, ∃ x ∈ S, f x = t S) ∧
      (∑ S ∈ H, w S * price U.card (t S)) ≤ 2*2^U.card * ∑ S ∈ H, w S := by
  induction U using Finset.strongInductionOn generalizing H with
  | _ U ih =>
    by_cases has : U.Nonempty
    · obtain ⟨x,hx,le⟩ := heavy U has size H w valid
      let Y := H.filter fun S => x ∈ S
      let Z := H.filter fun S => x ∉ S
      let V := U.erase x
      have split : V.card+1 = U.card := card_erase_add_one hx
      have small : V ⊂ U := erase_ssubset hx
      have keep : ∀ S ∈ Z, S ⊆ V ∧ S.card = m := by
        intro S hS
        obtain ⟨yes,out⟩ := mem_filter.mp hS
        obtain ⟨sub,sz⟩ := valid S yes
        exact ⟨fun y hy => mem_erase.mpr ⟨fun e => out (e ▸ hy), sub hy⟩,sz⟩
      obtain ⟨g,u,range,inj,hit,cost⟩ := ih V small (by omega) Z keep
      let f := fun y => if y = x then 0 else g y+1
      let t := fun S : Finset A => if x ∈ S then 0 else u S+1
      refine ⟨f,t,?_,?_,?_,?_⟩
      · intro y hy
        by_cases eq : y = x
        · simp [f,eq,card_pos.mpr has]
        have bound := range y (mem_erase.mpr ⟨eq,hy⟩)
        simp only [f,if_neg eq]
        omega
      · intro y hy z hz same
        by_cases a : y = x
        · by_cases b : z = x
          · exact a.trans b.symm
          simp [f,a,b] at same
        by_cases b : z = x
        · simp [f,a,b] at same
        apply inj (mem_erase.mpr ⟨a,hy⟩) (mem_erase.mpr ⟨b,hz⟩)
        simpa [f,a,b] using same
      · intro S hS
        by_cases good : x ∈ S
        · exact ⟨x,good,by simp [f,t,good]⟩
        obtain ⟨y,hy,e⟩ := hit S (mem_filter.mpr ⟨hS,good⟩)
        have ne : y ≠ x := fun e => good (e ▸ hy)
        exact ⟨y,hy,by simp [f,t,ne,good,e]⟩
      have partition (g : Finset A → ℕ) :
          (∑ S ∈ H, g S) = (∑ S ∈ Y, g S) + ∑ S ∈ Z, g S :=
        (sum_filter_add_sum_filter_not H (fun S => x ∈ S) g).symm
      have yes : (∑ S ∈ Y, w S * price U.card (t S)) = 2^U.card * ∑ S ∈ Y, w S := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S hS
        simp [t,(mem_filter.mp hS).2,price,mul_comm]
      have no : (∑ S ∈ Z, w S * price U.card (t S)) =
          3 * ∑ S ∈ Z, w S * price V.card (u S) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S hS
        simp only [t, if_neg (mem_filter.mp hS).2, ← split, step_price]
        ring
      rw [partition,yes,no,partition w,← split,pow_succ]
      change 2 * (∑ S ∈ Z, w S) ≤ ∑ S ∈ H, w S at le
      rw [partition w] at le
      linarith only [cost,Nat.mul_le_mul_left (2^V.card) le]
    have empty : U = ∅ := not_nonempty_iff_eq_empty.mp has
    have none : H = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro S hS
      have := card_le_card (valid S hS).1
      rw [empty,card_empty,(valid S hS).2] at this
      omega
    exact ⟨fun _ => 0,fun _ => 0,by simp [empty],by simp [empty],by simp [none],by simp [none]⟩

theorem permutation (m : ℕ) (pos : 0 < m) (H : Finset (Finset (Side m)))
    (w : Finset (Side m) → ℕ) (valid : ∀ S ∈ H, S.card = m) :
    ∃ (f : Side m ≃ Side m) (t : Finset (Side m) → ℕ),
      (∀ S ∈ H, ∃ x ∈ S, (f x).val = t S) ∧
      (∑ S ∈ H, w S * price (m+m) (t S)) ≤ 2*2^(m+m) * ∑ S ∈ H, w S := by
  obtain ⟨f,t,lt,inj,hit,cost⟩ := order (univ : Finset (Side m)) (by simp [Side])
    pos H w (fun S h => ⟨subset_univ _,valid S h⟩)
  let p : Side m → Side m := fun x => ⟨f x,by simpa [Side] using lt x (mem_univ _)⟩
  have inject : Function.Injective p := fun x y he =>
    inj (mem_univ _) (mem_univ _) (congrArg Fin.val he)
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inject),
    t,hit,by simpa [Side] using cost⟩

end Direct.Rankings
