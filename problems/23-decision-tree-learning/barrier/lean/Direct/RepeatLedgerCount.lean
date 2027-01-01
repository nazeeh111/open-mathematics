import Direct.RepeatDense
import Direct.RepeatNested

/-!
# Counting a dictionary of faces

A color records the final restriction on a common set B and all ordered
outside answers, including their length. Within each color the remaining
information is an ordered list of names. We count the lists, then the
colors, and apply the common-set estimate separately for every direction.
The last step charges each generated child to a parent and the actual
direction and answer, so only one factor of the dimension is needed.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Ledger

variable {I A : Type} [DecidableEq I] [Fintype I]

/-- Restriction to B, followed by the outside answers. The value `none`
also specifies a default answer (false) for an unpinned coordinate. -/
abbrev Color (B : Finset I) (R : ℕ) :=
  (B → Option Bool) × (Σ t : Fin (R+1), Fin t.val → Bool)

/-- Count every possible outside answer length, including zero. -/
theorem answer_count (R : ℕ) :
    (∑ t : Fin (R+1), 2^t.val) + 1 = 2^(R+1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin (R+1), 2^i.val) + 2^(R+1) + 1 = 2^(R+1+1)
    rw [pow_succ 2 (R+1)]
    omega

omit [Fintype I] in
/-- The restriction on each inside coordinate has three values.
The default completion costs no extra bit. -/
theorem color_count (B : Finset I) (R : ℕ) :
    Fintype.card (Color B R) ≤ 3^B.card * 2^(R+1) := by
  unfold Color
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ 1) (answer_count R).le)

/-- On one color, the names distinguish states. Tables can depend on
earlier names, and the chain of free sets may depend on the whole state. -/
def Listed (X : Type) (B : Finset I) (t L : ℕ) : Prop :=
  ∃ (w : X → Fin t → I) (S : X → Fin t → Finset B)
    (p : X → Fin t → I → Finset B → ℝ),
    (∀ a b, (∀ h, w a h = w b h) → a = b) ∧
    (∀ a b h, (∀ k, k < h → w a k = w b k) → p a h = p b h) ∧
    (∀ a h j x, 0 ≤ p a h j x) ∧
    (∀ a h x, (∑ j, p a h j x) ≤ 1) ∧
    (∀ a h k, h ≤ k → S a k ⊆ S a h) ∧
    (∀ a h, 1 ≤ (2 : ℝ)^L * Lists.avg (S a h) (p a h (w a h)))

/-- Split into colors, using each color's exact length. This avoids a
special padding letter and also covers an empty alphabet. -/
def Encoded (U : Finset A) (B : Finset I) (R L : ℕ) : Prop :=
  ∃ c : A → Color B R, ∀ k : Color B R,
    Listed ↥(U.filter fun a => c a = k) B k.2.1.val L

theorem listed_count {X : Type} [Fintype X] {B : Finset I} {t L : ℕ}
    (h : Listed X B t L) :
    Fintype.card X ≤ 2^(3*B.card + 2*(t*L)) := by
  obtain ⟨w, S, p, uniq, past, nonneg, budget, shrink, likely⟩ := h
  have bound := Lists.uniform_lists (L := L) univ w S p
    (fun a _ b _ => uniq a b) (fun a _ b _ => past a b)
    (fun a _ => nonneg a) (fun a _ => budget a)
    (fun a _ => shrink a) (fun a _ => likely a)
  simpa only [card_univ, Fintype.card_coe] using bound

theorem encoded_count {U : Finset A} {B : Finset I} {R L : ℕ}
    (h : Encoded U B R L) :
    U.card ≤ 3^B.card * 2^(3*B.card+R+1+2*R*L) := by
  obtain ⟨c, code⟩ := h
  calc
    _ = ∑ k, (U.filter fun a => c a = k).card := by
      simpa using (sum_card_fiberwise_eq_card_filter U univ c).symm
    _ ≤ ∑ _k : Color B R, 2^(3*B.card + 2*(R*L)) := by
      refine sum_le_sum fun k _ => ?_
      have small := listed_count (code k)
      rw [Fintype.card_coe] at small
      exact small.trans (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2
          (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ k.2.1.isLt))) _))
    _ = Fintype.card (Color B R) * 2^(3*B.card + 2*(R*L)) := by
      rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 3^B.card * 2^(R+1) * 2^(3*B.card + 2*(R*L)) :=
      Nat.mul_le_mul_right _ (color_count B R)
    _ = _ := by
      rw [Nat.mul_assoc (3^B.card), ← pow_add]
      congr 2
      ring

/-- The number of names allowed outside the common set. -/
def outside (D m : ℕ) : ℕ := min D (4*(m+2))

/-- One count per direction admitting a split. The common set need
only exist, since the encoding can be chosen for any such set. The
three possibilities per inside coordinate cost at most 8D bits in total,
since 3^5 = 243 ≤ 256. -/
theorem direction_count (f : Input I → Bool) (i : I) (S : Finset A)
    (supp : A → Finset I) (value : A → Input I) {m D L : ℕ}
    (width : ∀ u ∈ S, (supp u).card ≤ D)
    (split : ∀ u ∈ S, Fintype.card (Input I) ≤
      (Pivot.face (supp u) (value u) ∩ Pivot.pivots f i).card * 2^(3*D))
    (popular : m+2 ≤ D → ∀ u ∈ S, (Pivot.pivots f i).card ≤
      (Pivot.face (supp u) (value u) ∩ Pivot.pivots f i).card * 2^(m+2))
    (encode : ∀ B : Finset I, B.card ≤ 5*D →
      Encoded (S.filter fun u => (supp u \ B).card ≤ outside D m) B (outside D m) L) :
    S.card ≤ 2^(25*D + outside D m + 1 + 2 * outside D m * L) := by
  obtain ⟨B, hb, dense⟩ := Dense.pivotal_family f i S supp value width split popular
  have masks : 3^B.card ≤ 2^(8*D) := by
    refine (Nat.pow_le_pow_right (by decide) hb).trans ?_
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have localCount := (encoded_count (encode B hb)).trans (Nat.mul_le_mul_right _ masks)
  refine dense.trans ((Nat.mul_le_mul_left _ localCount).trans ?_)
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

omit [DecidableEq I] in
/-- A repeated insertion can only reduce the size. Each pair consisting
of a direction and a parent gives at most two children. -/
theorem children_count (U : Finset A) (root : A) (extend : A → I → Bool → A)
    (S : I → Finset A) {N : ℕ}
    (arrive : ∀ a ∈ U, a = root ∨ ∃ i, ∃ u ∈ S i, ∃ b, extend u i b = a)
    (count : ∀ i, (S i).card ≤ N) :
    U.card ≤ 1 + 2 * Fintype.card I * N := by
  let children (i : I) := (S i ×ˢ (univ : Finset Bool)).image fun z => extend z.1 i z.2
  have cover : U ⊆ insert root (univ.biUnion children) := by
    intro a ha
    rcases arrive a ha with eq | ⟨i, u, hu, b, eq⟩
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _,
      mem_image.mpr ⟨(u, b), mem_product.mpr ⟨hu, mem_univ _⟩, eq⟩⟩)
  have bound (i : I) : (children i).card ≤ N * 2 := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_right _ (count i)
  calc
    _ ≤ (univ.biUnion children).card + 1 :=
      (card_le_card cover).trans (card_insert_le _ _)
    _ ≤ (∑ _i : I, N * 2) + 1 :=
      Nat.add_le_add_right (card_biUnion_le.trans (sum_le_sum fun i _ => bound i)) _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]; ring

/-- Dictionary bound for arbitrary finite state data and explicit list
encodings. There is no need to charge an additional factor n for the
child direction, since it is already specified by the admitting family. -/
theorem dictionary_bound (f : Input I → Bool) (U : Finset A) (root : A)
    (extend : A → I → Bool → A) (S : I → Finset A) (supp : A → Finset I)
    (value : A → Input I) {m D L : ℕ}
    (arrive : ∀ a ∈ U, a = root ∨ ∃ i, ∃ u ∈ S i, ∃ b, extend u i b = a)
    (width : ∀ i, ∀ u ∈ S i, (supp u).card ≤ D)
    (split : ∀ i, ∀ u ∈ S i, Fintype.card (Input I) ≤
      (Pivot.face (supp u) (value u) ∩ Pivot.pivots f i).card * 2^(3*D))
    (popular : ∀ i, m+2 ≤ D → ∀ u ∈ S i, (Pivot.pivots f i).card ≤
      (Pivot.face (supp u) (value u) ∩ Pivot.pivots f i).card * 2^(m+2))
    (encode : ∀ i, ∀ B : Finset I, B.card ≤ 5*D →
      Encoded ((S i).filter fun u => (supp u \ B).card ≤ outside D m) B (outside D m) L) :
    U.card ≤ 1 + 2 * Fintype.card I * 2^(25*D + outside D m + 1 + 2 * outside D m * L) :=
  children_count U root extend S arrive fun i =>
    direction_count f i (S i) supp value (width i) (split i) (popular i) (encode i)

/-- Recover the original prefactor and exponent from the sharper count. -/
theorem weaken_cap (n D R L : ℕ) :
    1 + 2 * n * 2^(25*D + R + 1 + 2*R*L) ≤
      1 + 2 * n^2 * 2^(27*D + R + 1 + 2*R*L) :=
  Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) n))
    (Nat.pow_le_pow_right (by decide) (by omega))) _

/-- In particular the stated quadratic dictionary cap holds, even in
dimension zero. -/
theorem dictionary_cap (f : Input I → Bool) (U : Finset A) (root : A)
    (extend : A → I → Bool → A) (S : I → Finset A) (supp : A → Finset I)
    (value : A → Input I) {m D L : ℕ}
    (arrive : ∀ a ∈ U, a = root ∨ ∃ i, ∃ u ∈ S i, ∃ b, extend u i b = a)
    (width : ∀ i, ∀ u ∈ S i, (supp u).card ≤ D)
    (split : ∀ i, ∀ u ∈ S i, Fintype.card (Input I) ≤
      (Pivot.face (supp u) (value u) ∩ Pivot.pivots f i).card * 2^(3*D))
    (popular : ∀ i, m+2 ≤ D → ∀ u ∈ S i, (Pivot.pivots f i).card ≤
      (Pivot.face (supp u) (value u) ∩ Pivot.pivots f i).card * 2^(m+2))
    (encode : ∀ i, ∀ B : Finset I, B.card ≤ 5*D →
      Encoded ((S i).filter fun u => (supp u \ B).card ≤ outside D m) B (outside D m) L) :
    U.card ≤ 1 + 2 * (Fintype.card I)^2 * 2^(27*D + outside D m + 1 + 2 * outside D m * L) :=
  (dictionary_bound f U root extend S supp value arrive width split popular encode).trans
    (weaken_cap _ _ _ _)

end Direct.Repetition.Ledger
