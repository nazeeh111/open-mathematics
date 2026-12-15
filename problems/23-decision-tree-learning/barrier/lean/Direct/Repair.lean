import Direct.Inner
import Direct.Protocol

/-! Concatenate the binary inner code with an additive outer code.
Only the implication for zero symbols is needed from the outer code.
A support determined by the erasure set works for all messages. -/

open Finset
open scoped Classical BigOperators
noncomputable section

namespace Direct.Coding

variable {G V : Type} [Fintype V] {a b q : ℕ}

structure Outer (G V : Type) [Fintype V] (b q : ℕ) where
  encode : (G → Word b) → V → Word b
  add : ∀ x y, encode (x+y) = encode x + encode y
  erasures : ∀ Z : Finset V, 16 * Z.card ≤ Fintype.card V → ∀ g : G,
    ∃ U : Finset V, U.card ≤ q ∧ (∀ v ∈ U, v ∉ Z) ∧
      ∀ x, (∀ v ∈ U, encode x v = 0) → x g = 0

variable {m : ℕ} (idx : Fin m ↪ G × Fin b)

def pad (x : Word m) (g : G) (j : Fin b) : Bit :=
  if h : ∃ i, idx i = (g,j) then x (Classical.choose h) else 0

theorem pad_read (x : Word m) (i : Fin m) :
    pad idx x (idx i).1 (idx i).2 = x i := by
  have h : ∃ k, idx k = ((idx i).1,(idx i).2) := ⟨i,rfl⟩
  simp only [pad,dif_pos h,idx.injective (Classical.choose_spec h : idx _ = idx i)]

theorem pad_add (x y : Word m) : pad idx (x+y) = pad idx x + pad idx y := by
  funext g j
  by_cases h : ∃ i, idx i = (g,j) <;> simp [pad,h]

def damaged {N : ℕ} (e : (V × Fin (16*a)) ≃ Fin N)
    (Z : Finset (Fin N)) (v : V) : Finset (Fin (16*a)) :=
  univ.filter fun i => e (v,i) ∈ Z

def lost {N : ℕ} (e : (V × Fin (16*a)) ≃ Fin N) (Z : Finset (Fin N)) :=
  univ.filter fun v => 2*a ≤ (damaged e Z v).card

theorem loss_bound {N : ℕ} (e : (V × Fin (16*a)) ≃ Fin N) (Z : Finset (Fin N))
    (few : 128*Z.card ≤ Fintype.card V*(16*a)) (ha : 0 < a) :
    16 * (lost e Z).card ≤ Fintype.card V := by
  have total : (∑ v : V, (damaged e Z v).card) = Z.card := by
    have eq : (univ.filter fun p : V × Fin (16*a) => e p ∈ Z) = Z.map e.symm.toEmbedding := by
      ext p
      simp
    have h := congrArg Finset.card eq
    simp only [card_map,card_filter,Fintype.sum_prod_type] at h
    simpa only [damaged,card_filter] using h
  have bound := sum_le_sum (s := lost e Z) (f := fun _ => 2*a)
    (g := fun v => (damaged e Z v).card) (fun _ h => (mem_filter.mp h).2)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  have cap := bound.trans ((sum_le_sum_of_subset (subset_univ _)).trans_eq total)
  apply Nat.le_of_mul_le_mul_right _ ha
  linarith only [cap,few]

variable (outer : Outer G V b q) (M : Fin (16*a) → Word b)
    {N : ℕ} (e : (V × Fin (16*a)) ≃ Fin N)

def concatenate (x : Word m) (i : Fin N) :=
  dot (M (e.symm i).2) (outer.encode (pad idx x) (e.symm i).1)

theorem concatenate_add (x y : Word m) (i : Fin N) :
    concatenate idx outer M e (x+y) i =
      concatenate idx outer M e x i + concatenate idx outer M e y i := by
  simp only [concatenate,pad_add,outer.add,Pi.add_apply,dot_add]

theorem read_symbol
    (dist : ∀ x, x ≠ 0 → 2*a ≤ (univ.filter fun i => dot (M i) x ≠ 0).card)
    (Z : Finset (Fin N)) (v : V) (good : v ∉ lost e Z)
    (x : Word m) (zero : ∀ i, e (v,i) ∉ Z → concatenate idx outer M e x (e (v,i)) = 0) :
    outer.encode (pad idx x) v = 0 := by
  by_contra nz
  apply good
  refine mem_filter.mpr ⟨mem_univ _, (dist _ nz).trans (card_le_card ?_)⟩
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra fresh
  apply (mem_filter.mp hi).2
  simpa only [concatenate,e.symm_apply_apply] using zero i fresh

theorem concatenated_support
    (dist : ∀ x, x ≠ 0 → 2*a ≤ (univ.filter fun i => dot (M i) x ≠ 0).card)
    (ha : 0 < a) (Z : Finset (Fin N)) (few : 128*Z.card ≤ Fintype.card V*(16*a))
    (j : Fin m) :
    ∃ R : Finset (Fin N), R.card ≤ q*(16*a) ∧ (∀ i ∈ R, i ∉ Z) ∧
      ∀ x, x j = ∑ i ∈ R, concatenate idx outer M e x i := by
  obtain ⟨U,small,clean,recovers⟩ :=
    outer.erasures _ (loss_bound e Z few ha) (idx j).1
  let S := ((U ×ˢ (univ : Finset (Fin (16*a)))).map e.toEmbedding) \ Z
  have count : S.card ≤ q * (16*a) := by
    apply (card_le_card sdiff_subset).trans
    rw [card_map,card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ small
  have vanish : ∀ x, (∀ i ∈ S, concatenate idx outer M e x i = 0) → x j = 0 := by
    intro x zero
    have h := recovers (pad idx x) (by
      intro v hv
      apply read_symbol idx outer M e dist Z v (clean _ hv)
      intro i hi
      exact zero _ (mem_sdiff.mpr ⟨mem_map.mpr ⟨(v,i),
        mem_product.mpr ⟨hv,mem_univ _⟩,rfl⟩,hi⟩))
    rw [← pad_read idx x j,h]
    rfl
  obtain ⟨R,sub,agree⟩ := support_of_kernel _ (concatenate_add idx outer M e)
    S (fun x : Word m => x j) (fun _ _ => rfl) vanish
  exact ⟨R,(card_le_card sub).trans count,fun i hi => (mem_sdiff.mp (sub hi)).2,agree⟩

/-- The input code of the finite search really exists whenever an
outer code has the stated numerical dimensions and erasure radius. -/
theorem correctable_of_outer [Fintype G] {s : Parameters} (outer : Outer G V b q)
    (room : b < 2*a) (fit : m ≤ Fintype.card G*b)
    (length : s.N = Fintype.card V * (16*a))
    (erasures : 128*s.e ≤ s.N) (budget : q*(16*a) ≤ s.l) :
    ∃ E : s.Vectors m, (∀ x y i, E (x+y) i = E x i + E y i) ∧ Parameters.Correctable E := by
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (G × Fin b) by simpa using fit)
  let e : (V × Fin (16*a)) ≃ Fin s.N :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,length])
  obtain ⟨M,dist⟩ := inner_exists room
  refine ⟨concatenate idx outer M e,concatenate_add idx outer M e,?_⟩
  intro Z hz i
  have few := (Nat.mul_le_mul_left 128 hz).trans (erasures.trans_eq length)
  obtain ⟨R,small,avoids,recover⟩ :=
    concatenated_support idx outer M e dist (by omega) Z few i
  exact ⟨R,small.trans budget,avoids,recover⟩

end Direct.Coding
