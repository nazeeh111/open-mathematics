import Direct.ProbeMix
import Direct.ProbeSieve

/-! Connect the two local maps to the slot counts in the sieve.
A slot is a pair of a right vertex and an outer output position. -/

open Finset
open scoped Classical
noncomputable section

namespace Direct.Mix

variable {C R Y : Type} {b : ℕ}


theorem count_symbols [Fintype R] (s : R → C → Y) (v : Fin b → C) :
    (Sieve.used s v).card = ∑ j, (univ.image (fun i => s j (v i))).card := by
  let U := Sieve.used s v
  have all := sum_card_fiberwise_eq_card_filter U (univ : Finset R) Prod.fst
  rw [filter_eq_self.mpr (fun _ _ => mem_univ _)] at all
  apply all.symm.trans
  apply sum_congr rfl
  intro j _
  let add := fun y : Y => (j,y)
  have match_set : U.filter (fun x => x.1 = j) =
      (univ.image (fun i => s j (v i))).image add := by
    ext x
    constructor
    ·
      intro hx
      obtain ⟨hu,same⟩ := mem_filter.mp hx
      obtain ⟨⟨k,i⟩,_,rfl⟩ := mem_image.mp hu
      change k = j at same
      subst k
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ i),rfl⟩
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(j,i),mem_univ _,rfl⟩,rfl⟩
  have inj : Function.Injective add := fun _ _ h => congrArg Prod.snd h
  rw [match_set,card_image_of_injective _ inj]

variable {V J K A B : Type} [Fintype V] [Fintype J] [Fintype K]
    [DecidableEq V] [DecidableEq A] [DecidableEq B]
    (record : V → C → J → B) (outer : K → (J → B) → Y)

def symbols (j : V × K) (c : C) := outer j.2 (record j.1 c)

omit [Fintype J] [DecidableEq B] [DecidableEq V] in
theorem total_loss (v : Fin b → C) :
    (∑ y, ∑ k, (b - (univ.image (outer k ∘ (fun i => record y (v i)))).card)) +
      (Sieve.used (symbols record outer) v).card = Fintype.card (V × K)*b := by
  rw [count_symbols,Fintype.sum_prod_type,Fintype.card_prod,← sum_add_distrib]
  have one : ∀ y k, (univ.image (outer k ∘ (fun i => record y (v i)))).card ≤ b :=
    fun _ _ => card_image_le.trans (by simp)
  have group : ∀ y, (∑ k, (b - (univ.image (outer k ∘ (fun i => record y (v i)))).card)) +
      (∑ k, (univ.image fun i => symbols record outer (y,k) (v i)).card) = Fintype.card K*b := by
    intro y
    rw [← sum_add_distrib]
    apply sum_const_nat
    intro k _
    exact Nat.sub_add_cancel (one y k)
  rw [mul_assoc]
  exact sum_const_nat (fun y _ => group y)

variable (verify : V → C → Prop) (blocks : V → C → A)
    (port : J → V ≃ V) (code : J → A → B)

def poor (c : C) (x : V) := ¬verify x c

def errors (v : Fin b → C) (x : V) : Finset (Fin b) :=
  univ.filter fun i => poor verify (v i) x

omit [DecidableEq V] in
theorem by_table {z : ℕ} (v : Fin b → C)
    (ok : ∀ i, z*(univ.filter (poor verify (v i))).card ≤ Fintype.card V) :
    z*(∑ x, (errors verify v x).card) ≤ b*Fintype.card V := by
  have all := sum_le_sum (s := univ) (fun i _ => ok i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,← mul_sum] at all
  simp only [errors,poor,card_filter] at all ⊢
  rw [sum_comm]
  exact all

variable [Nonempty A] [Nonempty J] {q u : ℕ}

/-- Turn a loss bound of 163/1024 times the surplus into the
distinct-symbol premise with the full surplus. This only involves
counts, without rounding a probability to floating point. -/
theorem budget (v : Fin (q+1) → C) (mask : Finset ((V × K) × Y))
    (cost : u*mask.card + 2*(Fintype.card (V × K)*(q+1)) ≤
      u*(Fintype.card (V × K)*(q+1)))
    (ok : ∀ i, (1024*u)*(univ.filter (poor verify (v i))).card ≤ Fintype.card V)
    (trust : ∀ x j c, verify x c → record (port j x) c j = code j (blocks x c))
    (small : Loss code (q+1) (1024*u) 1)
    (big : Loss outer (q+1) (1024*u) 1)
    (separate : ∀ i j, i ≠ j → Fintype.card V ≤
      32*(opposed (fun x k => blocks x (v k)) (i,j)).card)
    (mix : Mixing port (q+1) (1024*u) 1) :
    Fintype.card (V × K)*(q+1)+u*mask.card ≤
      u*(Sieve.used (symbols record outer) v).card := by
  let W := fun y i => record y (v i)
  let G := fun x i => blocks x (v i)
  have good : ∀ x j, ∀ i ∉ errors verify v x, W (port j x) i j = code j (G x i) := by
    intro x j i outside
    apply trust
    by_contra neg
    exact outside (mem_filter.mpr ⟨mem_univ _,neg⟩)
  have exactCount := by_table verify v ok
  have small' : Loss code (Fintype.card (Fin (q+1))) (1024*u) 1 := by simpa only [Fintype.card_fin] using small
  have big' : Loss outer (Fintype.card (Fin (q+1))) (1024*u) 1 := by simpa only [Fintype.card_fin] using big
  have count := robust port G code outer W (errors verify v) good
    (by simpa only [one_mul,Fintype.card_fin] using exactCount) small' big'
    (fun z h => separate _ _ h) (by simpa only [Fintype.card_fin] using mix)
  have total := total_loss record outer v
  simp only [W,Fintype.card_fin, mul_one] at count
  rw [Fintype.card_prod] at total cost ⊢
  linarith only [count,cost,congrArg (fun t => u*t) total,Nat.zero_le (Fintype.card V*Fintype.card K*(q+1))]

end Direct.Mix
