import Barrier.Cube
import Direct.RepeatDenseMoment
import Direct.RepeatDenseCount

/-!
# Dense families on the Boolean cube

Point probabilities are at most 2^d times uniform. Every event in the
family forces the values of some listed coordinates. The event need not
be a full face. A large intersection forces the values on the union, so
the two tuple counts give one set of names shared by many events.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Dense

variable {I A K : Type} [DecidableEq I] [Fintype I]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A density bound and agreement on a fixed set of bits together
bound the probability of an arbitrary subset of a face. -/
theorem pinned_mass (w : Input I → K) {d : ℕ}
    (density : ∀ x, w x * (Fintype.card (Input I) : K) ≤ 2 ^ d)
    (p : Input I → Prop) (S : Finset I)
    (fixed : ∀ x y, p x → p y → Agrees S x y) :
    mass w p * 2 ^ S.card ≤ 2 ^ d := by
  let C := univ.filter p
  have pin : C.card * 2 ^ S.card ≤ Fintype.card (Input I) := by
    rcases C.eq_empty_or_nonempty with empty | ⟨y, hy⟩
    · simp [empty]
    exact pinned_bound C S y fun x hx => fixed x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have pins : (C.card : K) * 2 ^ S.card ≤ (Fintype.card (Input I) : K) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := K)).mpr pin
  have total : mass w p * (Fintype.card (Input I) : K) ≤ (C.card : K) * 2 ^ d := by
    unfold mass
    rw [sum_mul, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => density x
  have two : (0 : K) ≤ 2 := by norm_num
  have pos : (0 : K) < Fintype.card (Input I) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = mass w p * (Fintype.card (Input I) : K) * 2 ^ S.card := by ac_rfl
    _ ≤ (C.card : K) * 2 ^ d * 2 ^ S.card :=
      mul_le_mul_of_nonneg_right total (pow_nonneg two _)
    _ = 2 ^ d * ((C.card : K) * 2 ^ S.card) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left pins (pow_nonneg two _)

/-- A strict threshold saves one bit in the integral support bound. -/
theorem intersection_pins (w : Input I → K) (hit : A → Input I → Prop)
    (supp : A → Finset I) {d e t : ℕ}
    (density : ∀ x, w x * (Fintype.card (Input I) : K) ≤ 2 ^ d)
    (fixed : ∀ f x y, hit f x → hit f y → Agrees (supp f) x y)
    (q : Fin t → A) (high : 1 < overlap w hit q * 2 ^ e) :
    (names supp q).card < d + e := by
  have bound : overlap w hit q * 2 ^ (names supp q).card ≤ 2 ^ d := by
    refine pinned_mass w density _ _ ?_
    intro x y hx hy j hj
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hj
    exact fixed (q i) x y (hx i) (hy i) j hi
  have two : (1 : K) < 2 := by norm_num
  have pos := zero_lt_one.trans two
  apply (pow_lt_pow_iff_right₀ two).mp
  calc
    (2 : K) ^ (names supp q).card = 1 * 2 ^ (names supp q).card := (one_mul _).symm
    _ < overlap w hit q * 2 ^ e * 2 ^ (names supp q).card :=
      mul_lt_mul_of_pos_right high (pow_pos pos _)
    _ = overlap w hit q * 2 ^ (names supp q).card * 2 ^ e := by ac_rfl
    _ ≤ 2 ^ d * 2 ^ e := mul_le_mul_of_nonneg_right bound (pow_pos pos _).le
    _ = _ := (pow_add _ _ _).symm

/-- Flexible counting bound for any number of draws. The first budget
limits the union size. The second ensures a draw adds at most R names. -/
theorem dense_supports [Fintype A] [Nonempty A] (w : Input I → K)
    (hit : A → Input I → Prop) (supp : A → Finset I) {a d t b R : ℕ}
    (hw : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1)
    (density : ∀ x, w x * (Fintype.card (Input I) : K) ≤ 2 ^ d)
    (fixed : ∀ f x y, hit f x → hit f y → Agrees (supp f) x y)
    (popular : ∀ f, 1 ≤ mass w (hit f) * 2 ^ a)
    (budget : d + a*t ≤ b) (growth : d + a*t < t * (R + 1)) :
    ∃ B : Finset I, B.card ≤ b ∧
      Fintype.card A ≤ t * 2 ^ (a*t+1) * (near supp R B).card := by
  refine extract_family supp ((popular_intersections w hit hw norm popular t).trans
    (Nat.mul_le_mul_right _ (card_le_card ?_)))
  intro q hq
  have sz := intersection_pins w hit supp density fixed q (mem_filter.mp hq).2
  exact mem_filter.mpr ⟨mem_univ _, by unfold small; omega⟩

/-- Finset interface for a family of partial assignments. Only entries
of the value vector in the listed support matter. -/
theorem dense_faces (w : Input I → K) (S : Finset A) (supp : A → Finset I)
    (value : A → Input I) {a d t b R : ℕ} (nonempty : S.Nonempty)
    (hw : ∀ x, 0 ≤ w x) (norm : ∑ x, w x = 1)
    (density : ∀ x, w x * (Fintype.card (Input I) : K) ≤ 2 ^ d)
    (popular : ∀ f ∈ S, 1 ≤ mass w (fun x => Agrees (supp f) x (value f)) * 2 ^ a)
    (budget : d + a*t ≤ b) (growth : d + a*t < t * (R + 1)) :
    ∃ B : Finset I, B.card ≤ b ∧
      S.card ≤ t * 2 ^ (a*t+1) * (S.filter fun f => (supp f \ B).card ≤ R).card := by
  letI : Nonempty S := nonempty.to_subtype
  let hit (f : S) (x : Input I) := Agrees (supp f.val) x (value f.val)
  have fixed (f : S) (x y : Input I) (hx : hit f x) (hy : hit f y) : Agrees (supp f.val) x y :=
    fun j hj => (hx j hj).trans (hy j hj).symm
  obtain ⟨B, hb, count⟩ := dense_supports w hit (fun f : S => supp f.val) hw norm density
    fixed (fun f => popular f.val f.property) budget growth
  refine ⟨B, hb, ?_⟩
  have localCount : (near (fun f : S => supp f.val) R B).card =
      (S.filter fun f => (supp f \ B).card ≤ R).card := by
    change (S.attach.filter fun f => (supp f.val \ B).card ≤ R).card = _
    rw [filter_attach (fun f => (supp f \ B).card ≤ R), card_map, card_attach]
  rwa [Fintype.card_coe, localCount] at count

end Direct.Repetition.Dense
