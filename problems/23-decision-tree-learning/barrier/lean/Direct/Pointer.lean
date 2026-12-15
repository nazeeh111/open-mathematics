import Barrier.Reduction
import Barrier.Extract

/-! One public Boolean function for a family of sets. No cover is
used in its definition. Equality of pointers and the orientation of
a comparison are checked directly on the raw bits. -/

open Finset UniformBarrier

namespace Direct.Pointer

abbrev Raw (R : Type) (b : ℕ) := (R × Fin b) ⊕ (R × R)

variable {R J : Type} [Fintype R] [LinearOrder R] [Fintype J]
    {p b : ℕ} (members : J → Finset R) (cluster : R → Fin p)
    (name : J → Input (Fin b))

def ptr (b : ℕ) (r : R) : Finset (Raw R b) :=
  univ.image fun i => .inl (r,i)

def pair (b : ℕ) (r s : R) : Raw R b :=
  .inr (min r s, max r s)

def comparisons (b : ℕ) (j : J) (r : R) : Finset (Raw R b) :=
  (univ.filter fun s => cluster s = cluster r ∧ s ∉ members j).image (pair b r)

def support (b : ℕ) (j : J) : Finset (Raw R b) :=
  (members j).biUnion fun r => ptr b r ∪ comparisons members cluster b j r

def want (j : J) : Input (Raw R b)
  | .inl z => name j z.2
  | .inr z => decide (z.2 ∈ members j)

def ticket (j : J) (x : Input (Raw R b)) : Bool :=
  decide (∀ i ∈ support members cluster b j, x i = want members name j i)

def answer (x : Input (Raw R b)) : Bool :=
  decide (∃ j, ticket members cluster name j x = true)

def charge (x : Input (Raw R b)) (i : Raw R b) : R :=
  match i with
  | .inl z => z.1
  | .inr z => if x i then z.1 else z.2

omit [Fintype J] [Fintype R] in
theorem ptr_card (b : ℕ) (r : R) : (ptr b r).card = b := by
  have hinj : Function.Injective (fun i : Fin b => (Sum.inl (r, i) : Raw R b)) := fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)
  simp [ptr, card_image_of_injective _ hinj]

omit [Fintype J] in
theorem ptr_sub (b : ℕ) {j : J} {r : R} (hr : r ∈ members j) :
    ptr b r ⊆ support members cluster b j := by
  intro i hi
  exact mem_biUnion.mpr ⟨r,hr,mem_union_left _ hi⟩

omit [Fintype J] in
theorem support_size {B w : ℕ} (b : ℕ)
    (cap : ∀ i, (univ.filter fun s => cluster s = i).card ≤ B)
    (freq : ∀ j, (members j).card ≤ w) (j : J) :
    (support members cluster b j).card ≤ w * (b+B) := by
  unfold support
  refine (card_biUnion_le_card_mul _ _ (b+B) ?_).trans (Nat.mul_le_mul_right _ (freq j))
  intro r _
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (ptr_card b r).le
  refine card_image_le.trans ((card_le_card ?_).trans (cap (cluster r)))
  exact fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩

omit [Fintype J] in
theorem conflict_charge {j : J} {x : Input (Raw R b)} {i : Raw R b}
    (hin : i ∈ support members cluster b j)
    (wrong : x i ≠ want members name j i) : charge x i ∈ members j := by
  obtain ⟨r,hr,h⟩ := mem_biUnion.mp hin
  rcases mem_union.mp h with hp | hc
  · obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact hr
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hc
  have miss := (mem_filter.mp hs).2.2
  rcases le_total r s with le | le
  · simp [pair, min_eq_left le, max_eq_right le, want, miss] at wrong
    simp [charge, pair, min_eq_left le, max_eq_right le, wrong, hr]
  simp [pair, min_eq_right le, max_eq_left le, want, hr] at wrong
  simp [charge, pair, min_eq_right le, max_eq_left le, wrong, hr]

theorem answer_spec (x : Input (Raw R b)) :
    answer members cluster name x = true ↔
      ∃ j, Agrees (support members cluster b j) x (want members name j) := by
  simp [answer, ticket, Agrees]

/-- Every element missed by the charged rows is still possible. -/
theorem force {j : J} {x : Input (Raw R b)} {P : Finset (Raw R b)} {W : ℕ}
    (fits : (support members cluster b j).card ≤ W)
    (missed : ∀ r ∈ P.image (charge x), r ∉ members j) :
    CanForce (answer members cluster name) W P x := by
  let S := support members cluster b j
  let y := fun i => if i ∈ S then want members name j i else x i
  refine ⟨S, fits, y, ?_, ?_⟩
  · intro i hi
    by_cases he : i ∈ S
    · have eq : x i = want members name j i := Classical.byContradiction fun hn =>
        missed _ (mem_image_of_mem _ hi) (conflict_charge members cluster name he hn)
      simp [y, he, eq]
    simp [y, he]
  intro z hz
  refine (answer_spec members cluster name _).mpr ⟨j,?_⟩
  intro i hi
  exact (hz i hi).trans (if_pos hi)

theorem dense {W K : ℕ}
    (fits : ∀ j, (support members cluster b j).card ≤ W)
    (no : ∀ U : Finset R, U.card ≤ K → ∃ j, ∀ r ∈ U, r ∉ members j) :
    DenseOne (answer members cluster name) K W := by
  intro P hp x
  obtain ⟨j, hj⟩ := no (P.image (charge x)) (card_image_le.trans hp)
  exact force members cluster name (fits j) hj

theorem zeros
    (nonempty : ∀ j, (members j).Nonempty) (rare : 2 * Fintype.card J ≤ 2^b) :
    Fintype.card (Input (Raw R b)) ≤
      2 * (univ.filter fun x => answer members cluster name x = false).card := by
  let H := fun j x => ticket members cluster name j x = true
  have width : ∀ j, b ≤ (support members cluster b j).card := by
    intro j
    obtain ⟨r,hr⟩ := nonempty j
    exact (ptr_card b r).ge.trans (card_le_card (ptr_sub members cluster b hr))
  have h := guard_bound H b (support members cluster b) (want members name) (fun j x hx => of_decide_eq_true (p := ∀ i ∈ support members cluster b j, x i = want members name j i) hx) width
  have eq : (univ.biUnion fun j => univ.filter (H j)) =
      (univ.filter fun x => answer members cluster name x = true) := by
    ext x
    simp [answer, H]
  rw [eq] at h
  have split := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Input (Raw R b)))) (fun x => answer members cluster name x = true)
  simp only [card_univ, Bool.not_eq_true] at split
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := b))
  linarith only [h, Nat.mul_le_mul_right (Fintype.card (Input (Raw R b))) rare, congrArg (fun z => z * 2^b) split]

/-- One consistent path of a sufficiently accurate explicit tree gives
a cover simply by assigning a row to each tested coordinate. -/
theorem extract {K W : ℕ} (fits : ∀ j, (support members cluster b j).card ≤ W)
    (nonempty : ∀ j, (members j).Nonempty) (rare : 2 * Fintype.card J ≤ 2^b)
    (t : UniformBarrier.Tree (Raw R b)) (small : 4 * t.leaves ≤ 2^K)
    (acc : 4 * (univ.filter fun x => (t.run x != answer members cluster name x) = true).card * 2^W <
      Fintype.card (Input (Raw R b))) :
    ∃ x, t.run x = false ∧ (t.tested x).card ≤ K ∧
      ∀ j, ∃ r ∈ (t.tested x).image (charge x), r ∈ members j := by
  by_contra! h
  apply (Nat.not_le_of_gt acc)
  apply Contact.error (zeros members cluster name nonempty rare) small
  intro x _ hz hp
  rw [empty_union] at hp ⊢
  obtain ⟨j,hj⟩ := h x hz hp
  exact force members cluster name (fits j) hj

/-- The local assertion is that a successful element is incident to r. -/
def here (r : R) (x : Input (Raw R b)) : Prop :=
  ∃ j, r ∈ members j ∧ Agrees (support members cluster b j) x (want members name j)

def readPtr (r : R) (x : Input (Raw R b)) : Input (Fin b) :=
  fun i => x (.inl (r,i))

omit [Fintype J] in
theorem identified (r : R) (a x : Input (Raw R b))
    (agree : Agrees (ptr b r) x a) (j : J) (hr : r ∈ members j)
    (ok : Agrees (support members cluster b j) x (want members name j)) :
    name j = readPtr r a := by
  funext i
  have hp : Sum.inl (r,i) ∈ ptr b r := mem_image_of_mem _ (mem_univ i)
  exact (ok _ (ptr_sub members cluster b hr hp)).symm.trans (agree _ hp)

omit [Fintype J] in
theorem one_row {W : ℕ} (r : R)
    (fits : ∀ j, (support members cluster b j).card ≤ W)
    (inj : Function.Injective name) :
    Builds (here members cluster name r) (2^b*(1+W)) := by
  classical
  have localTree : ∀ a : Input (Raw R b), ∃ t : UniformBarrier.Tree (Raw R b), t.leaves ≤ 1+W ∧
      ∀ x, True → Agrees (ptr b r) x a → (t.run x = true ↔ here members cluster name r x) := by
    intro a
    by_cases candidate : ∃ j, r ∈ members j ∧ name j = readPtr r a
    · obtain ⟨j,hr,he⟩ := candidate
      obtain ⟨t,ht,run⟩ := trie (support members cluster b j) {want members name j}
      refine ⟨t,?_,?_⟩
      · exact ht.trans (by simpa using Nat.add_le_add_left (fits j) 1)
      intro x _ agree
      rw [run]
      simp only [mem_singleton, exists_eq_left]
      refine ⟨fun h => ⟨j,hr,h⟩,?_⟩
      rintro ⟨k,hk,hx⟩
      have eq := inj ((identified members cluster name r a x agree k hk hx).trans he.symm)
      exact eq ▸ hx
    refine ⟨.leaf false, by simp [UniformBarrier.Tree.leaves], ?_⟩
    intro x _ agree
    refine ⟨fun h => Bool.noConfusion h, ?_⟩
    rintro ⟨k,hk,hx⟩
    exact (candidate ⟨k,hk,identified members cluster name r a x agree k hk hx⟩).elim
  obtain ⟨t,ht,run⟩ := read_on (ptr b r) (fun _ => True) (here members cluster name r) (1+W) localTree
  exact ⟨t, by simpa only [ptr_card] using ht, fun x => run x trivial⟩

omit [Fintype J] in
theorem move {r s : R} (same : cluster r = cluster s) (x : Input (Raw R b))
    (success : here members cluster name r x)
    (loses : x (pair b r s) = decide (r < s)) :
    here members cluster name s x := by
  obtain ⟨j,hr,hj⟩ := success
  refine ⟨j, ?_, hj⟩
  by_contra hn
  have bit : pair b r s ∈ support members cluster b j := mem_biUnion.mpr ⟨r,hr, mem_union_right _ (mem_image_of_mem (pair b r) (mem_filter.mpr ⟨mem_univ _,same.symm,hn⟩))⟩
  have eq := (hj _ bit).symm.trans loses
  rcases le_or_gt s r with h | h
  · simp [want, pair, max_eq_left h, hr, not_lt.mpr h] at eq
  simp [want, pair, max_eq_right h.le, hn, h] at eq

/-- All input coordinates and answers are chosen before the cover.
The tree may depend on the cover. -/
theorem exact_tree {W k : ℕ} (fits : ∀ j, (support members cluster b j).card ≤ W)
    (inj : Function.Injective name) (U : Finset R)
    (cost : U.card ≤ k) (cover : ∀ j, ∃ r ∈ U, r ∈ members j) :
    Builds (fun x => answer members cluster name x = true) (2^k * (2^b*(1+W))^p) := by
  have pairs : ∀ r s, r ≠ s → cluster r = cluster s →
      ∃ i v, (∀ x, here members cluster name r x → x i = v → here members cluster name s x) ∧
      (∀ x, here members cluster name s x → x i = !v → here members cluster name r x) := by
    intro r s ne same
    refine ⟨pair b r s, decide (r < s), move members cluster name same, ?_⟩
    intro x hx eq
    apply move members cluster name same.symm x hx
    have h : (s < r) ↔ ¬ r < s := lt_iff_le_and_ne.trans (by simp [ne.symm])
    simpa only [pair, min_comm, max_comm, h, decide_not] using eq
  have pos : 1 ≤ 2^b*(1+W) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have H := tournament (here members cluster name) U cluster pairs pos (fun r => one_row members cluster name r fits inj)
  rw [Fintype.card_fin] at H
  apply builds_mono H (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) cost))
  intro x
  rw [answer_spec]
  constructor
  · rintro ⟨r,_,j,_,ok⟩
    exact ⟨j,ok⟩
  rintro ⟨j,ok⟩
  obtain ⟨r,hr,hm⟩ := cover j
  exact ⟨r,hr,j,hm,ok⟩

end Direct.Pointer
