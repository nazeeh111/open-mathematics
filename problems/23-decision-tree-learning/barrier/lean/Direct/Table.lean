import Direct.Counting
import Mathlib.Data.Nat.Choose.Bounds
import Direct.Blocks

/-! Direct tail estimate for simultaneous list recovery.
Use the entire random table as the probability space. A failure
supplies T distinct words, p positions, and short lists of 2u symbols.
Allowing the list names at every position slightly enlarges the count. -/

open Finset
open scoped BigOperators
open scoped Classical

namespace Direct.Count

variable {I L A : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Nonempty A]

def symbols (M : Finset (L × A)) (i : L) :=
  (M.filter (fun w => w.1 = i)).image Prod.snd

omit [Fintype A] [Nonempty A] in
theorem half (M : Finset (L × A)) {u p : ℕ}
    (hu : 0 < u) (even : Fintype.card L = 2*p)
    (cost : M.card ≤ u * Fintype.card L) :
    ∃ S : Finset L, S.card = p ∧ ∀ i ∈ S, (symbols M i).card ≤ 2*u := by
  let H := univ.filter fun i => 2*u < (symbols M i).card
  have total := sum_fiberwise M Prod.fst (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at total
  have bound : (∑ _ ∈ H, 2*u) ≤ ∑ i ∈ H, (M.filter fun w => w.1 = i).card :=
    sum_le_sum fun _ hx => le_trans (mem_filter.mp hx).2.le card_image_le
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  have cap := bound.trans ((sum_le_sum_of_subset (subset_univ H)).trans (total.le.trans cost))
  rw [even, ← mul_assoc u 2 p, mul_comm u 2, mul_comm H.card] at cap
  have few : H.card ≤ p := Nat.le_of_mul_le_mul_left cap (by omega)
  have big := card_compl_add_card H
  rw [even] at big
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show p ≤ Hᶜ.card by omega)
  refine ⟨S,sz,fun i hi => le_of_not_gt ?_⟩
  intro bad
  exact mem_compl.mp (sub hi) (mem_filter.mpr ⟨mem_univ _,bad⟩)

omit [Fintype A] [DecidableEq A] in
theorem name_small (S : Finset A) {q : ℕ} (fit : S.card ≤ q) :
    ∃ f : Fin q → A, ∀ a ∈ S, ∃ i, f i = a := by
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card S ≤ Fintype.card (Fin q) by simpa using fit)
  let f := fun i => if h : ∃ s : S, idx s = i then (Classical.choose h).val else Classical.arbitrary A
  refine ⟨f,fun x hx => ⟨idx ⟨x,hx⟩,?_⟩⟩
  let s : S := ⟨x,hx⟩
  have h : ∃ j : S, idx j = idx s := ⟨s,rfl⟩
  have eq : Classical.choose h = s := idx.injective (Classical.choose_spec h)
  change f (idx s) = _
  simp only [f, dif_pos h, eq, s]

abbrev Enc (I L A : Type) := (I → Bit) → L → A
abbrev Witness (I L A : Type) (u T : ℕ) :=
  (Fin T → I → Bit) × Finset L × (L → Fin (2*u) → A)

def contains {u T : ℕ} (p : ℕ) (w : Witness I L A u T) (t : Enc I L A) : Prop :=
  Function.Injective w.1 ∧ w.2.1.card = p ∧
  ∀ v ∈ univ.image w.1, ∀ i ∈ w.2.1, ∃ a, w.2.2 i a = t v i

omit [Fintype A] in
theorem failure_witness {u T p : ℕ} (hu : 0 < u) (even : Fintype.card L = 2*p)
    (t : Enc I L A) (fail : ¬ ListBound t (u * Fintype.card L) T) :
    ∃ w : Witness I L A u T, contains p w t := by
  unfold ListBound at fail
  push_neg at fail
  obtain ⟨M,cost,many⟩ := fail
  obtain ⟨S,sz,small⟩ := half M hu even cost
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin T) ≤ Fintype.card (bags t M) by simpa using many.le)
  let v := fun i => (idx i).val
  have choose : ∀ i, ∃ f : Fin (2*u) → A, i ∈ S → ∀ a ∈ symbols M i, ∃ j, f j = a := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨f,hf⟩ := name_small (symbols M i) (small i hi)
      exact ⟨f,fun _ => hf⟩
    exact ⟨fun _ => Classical.arbitrary A,fun h => (hi h).elim⟩
  choose words hw using choose
  refine ⟨(v,S,words),fun _ _ eq => idx.injective (Subtype.ext eq),sz,?_⟩
  intro word hword i hi
  obtain ⟨l,_,rfl⟩ := mem_image.mp hword
  apply hw i hi
  have mem := (mem_filter.mp (idx l).property).2 i
  exact mem_image.mpr ⟨(i,t (v l) i),mem_filter.mpr ⟨mem,rfl⟩,rfl⟩

/-- Encoding a short list at every position costs some unused
entries. The bound includes those entries. -/
def TableCost (H W len u T p : ℕ) : Prop :=
  36*(W^T * (2^len * (H^(2*u))^len)) * (2*u)^(T*p) ≤ H^(T*p)

/-- The table is sampled once, before the adversarial list masks. -/
theorem list_count {u T p : ℕ} (hu : 0 < u) (even : Fintype.card L = 2*p)
    (cost : TableCost (Fintype.card A) (2^Fintype.card I) (Fintype.card L) u T p) :
    36 * (univ.filter fun t : Enc I L A => ¬ ListBound t (u*Fintype.card L) T).card ≤
      Fintype.card (Enc I L A) := by
  classical
  let fail := fun w : Witness I L A u T => univ.filter (contains p w)
  refine union_bound _ fail ?_ (Nat.pow_pos Fintype.card_pos (n := T*p) : 0 < (Fintype.card A)^(T*p)) (B := (2*u)^(T*p)) ?_ ?_
  · intro t ht
    obtain ⟨w, hw⟩ := failure_witness hu even t (mem_filter.mp ht).2
    exact ⟨w, mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  · simpa only [Witness, TableCost, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Bit, ZMod.card] using cost
  intro w
  obtain empty | ⟨t,ht⟩ := (fail w).eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨_,inj,sz,_⟩ := mem_filter.mp ht
  let pos := (univ.image w.1) ×ˢ w.2.1
  let letters := fun z : (I → Bit) × L => univ.image (w.2.2 z.2)
  have npos : pos.card = T*p := by simp [pos, card_product, card_image_of_injective _ inj, sz]
  rw [← npos]
  refine restrict_via (Equiv.curry (I → Bit) L A).symm _ pos letters ?_ ?_
  · exact fun z _ => card_image_le.trans (by simp)
  intro f hf z hz
  obtain ⟨hv,hi⟩ := mem_product.mp hz
  obtain ⟨a,ha⟩ := (mem_filter.mp hf).2.2.2 _ hv _ hi
  exact mem_image.mpr ⟨a,mem_univ _,ha⟩

end Direct.Count
