/-
Adapted from two Apache-2.0 files in lefttosolve2/open-math-agents
at 9e8d0ebeb5162e75324a19e809306f46e0fa937a. See LICENSE-OMA.
  statements/opg-adams-conjecture.lean by @LordMike (cycle and reversal definitions)
  proofs/opg-adams-conjecture.R3.H1.lean by @zaileron (simple path bridge)
Changes here restrict the files to the definitions and gain lemmas,
use focused imports, and leave out the upstream challenge declaration.
-/
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Prod

namespace OMA.S_opg_adams_conjecture

/-- The arc sets of the directed cycles (of length at least 3) of the digraph `adj` on `Fin n`. -/
def cycles {n : ℕ} (adj : Fin n → Fin n → Prop) : Set (Finset (Fin n × Fin n)) :=
  {C | ∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
    (∀ p ∈ l.zip (l.rotate 1), adj p.1 p.2) ∧ C = (l.zip (l.rotate 1)).toFinset}

/-- Reversal of the arc `a -> b`. -/
def reverse {n : ℕ} (adj : Fin n → Fin n → Prop) (a b : Fin n) : Fin n → Fin n → Prop :=
  fun x y => (adj x y ∧ ¬ (x = a ∧ y = b)) ∨ (x = b ∧ y = a)

end OMA.S_opg_adams_conjecture

namespace OMA.AdamBridge

open OMA.S_opg_adams_conjecture

/-! ## Simple directed paths -/

/-- The simple directed paths from `x` to `y` in the digraph `adj`: the duplicate-free vertex
lists that start at `x`, end at `y`, and have every pair of consecutive vertices adjacent
(`List.IsChain` is the current name of `List.Chain'`). -/
def pathSet {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : Set (List (Fin n)) :=
  {l | l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y}

/-- The number of simple directed paths from `x` to `y`. -/
noncomputable def pathCount {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : ℕ :=
  (pathSet adj x y).ncard

theorem mem_pathSet_iff {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) (l : List (Fin n)) :
    l ∈ pathSet adj x y ↔
      l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y :=
  Iff.rfl

/-! ## List facts -/

section ListFacts

variable {α : Type*}

theorem zip_cons_append_singleton (y : α) : ∀ (x : α) (t : List α),
    (x :: t).zip (t ++ [y]) = (x :: t).zip t ++ [((x :: t).getLast (List.cons_ne_nil x t), y)]
  | x, [] => by simp
  | x, z :: t => by
    rw [List.cons_append, List.zip_cons_cons, zip_cons_append_singleton y z t, List.zip_cons_cons]
    simp

theorem exists_eq_cons_of_head? {l : List α} {x : α} (hx : l.head? = some x) :
    ∃ t, l = x :: t :=
  List.head?_eq_some_iff.1 hx

/-- The arcs of the closed walk along `l` are the arcs of the path `l` and the closing arc. -/
theorem mem_zip_rotate_one {l : List α} {x y : α} (hx : l.head? = some x)
    (hy : l.getLast? = some y) (p : α × α) :
    p ∈ l.zip (l.rotate 1) ↔ p ∈ l.zip l.tail ∨ p = (y, x) := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  have hy' : (x :: t).getLast (List.cons_ne_nil x t) = y := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t)] at hy
    exact Option.some.inj hy
  have hrot : (x :: t).rotate 1 = t ++ [x] := by simp
  rw [hrot, zip_cons_append_singleton, List.mem_append, List.mem_singleton, hy', List.tail_cons]

/-- Rotating a list does not change the arcs of its closed walk. -/
theorem mem_zip_rotate_rotate (l : List α) (k : ℕ) (p : α × α) :
    p ∈ (l.rotate k).zip ((l.rotate k).rotate 1) ↔ p ∈ l.zip (l.rotate 1) := by
  have h1 : (l.rotate k).rotate 1 = (l.rotate 1).rotate k := by
    rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [h1, List.zip_eq_zipWith, List.zip_eq_zipWith,
    ← List.zipWith_rotate_distrib _ _ _ _ (by simp), List.mem_rotate]

theorem isChain_iff_forall_zip_tail (R : α → α → Prop) : ∀ l : List α,
    l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [x] => by simp
  | x :: y :: t => by
    rw [List.isChain_cons_cons, isChain_iff_forall_zip_tail R (y :: t)]
    simp

/-- In a duplicate-free list, no arc of the path ends at its first vertex. -/
theorem snd_ne_of_mem_zip_tail {l : List α} {x : α} (hl : l.Nodup) (hx : l.head? = some x)
    {p : α × α} (hp : p ∈ l.zip l.tail) : p.2 ≠ x := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  intro h
  have h2 : p.2 ∈ t := (List.of_mem_zip hp).2
  rw [h] at h2
  exact (List.nodup_cons.1 hl).1 h2

/-- A duplicate-free list is determined by its first vertex and its set of path arcs. -/
theorem eq_of_head_of_zip_tail : ∀ (l l' : List α), l.Nodup → l'.Nodup → l.head? = l'.head? →
    (∀ p, p ∈ l.zip l.tail ↔ p ∈ l'.zip l'.tail) → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | [x], [x'], _, _, h, _ => by simpa using h
  | [x], x' :: y' :: t', _, _, _, H => by
    exfalso
    have := (H (x', y')).2 (by simp)
    simp at this
  | x :: y :: t, [x'], _, _, _, H => by
    exfalso
    have := (H (x, y)).1 (by simp)
    simp at this
  | x :: y :: t, x' :: y' :: t', hl, hl', h, H => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    have hxy : y = y' := by
      have h1 := (H (x, y)).1 (by simp)
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd (List.of_mem_zip h1).1 (List.nodup_cons.1 hl').1
    subst hxy
    have key : ∀ p, p ∈ (y :: t).zip (y :: t).tail ↔ p ∈ (y :: t').zip (y :: t').tail := by
      intro p
      have hp := H p
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp ⊢
      constructor
      · intro hp1
        rcases hp.1 (Or.inr hp1) with h2 | h2
        · subst h2
          exact absurd (List.of_mem_zip hp1).1 (List.nodup_cons.1 hl).1
        · exact h2
      · intro hp1
        rcases hp.2 (Or.inr hp1) with h2 | h2
        · subst h2
          exact absurd (List.of_mem_zip hp1).1 (List.nodup_cons.1 hl').1
        · exact h2
    rw [eq_of_head_of_zip_tail (y :: t) (y :: t') hl.of_cons hl'.of_cons rfl key]

/-- A duplicate-free list from `a` to `b` whose path uses the arc `(a, b)` is `[a, b]`. -/
theorem eq_pair_of_mem_zip_tail {l : List α} {a b : α} (hl : l.Nodup) (ha : l.head? = some a)
    (hb : l.getLast? = some b) (hp : (a, b) ∈ l.zip l.tail) : l = [a, b] := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? ha
  rcases t with _ | ⟨y, t⟩
  · simp at hp
  · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at hp
    rcases hp with hy | hp
    · subst hy
      rcases t with _ | ⟨z, t⟩
      · rfl
      · exfalso
        have hmem : b ∈ z :: t := by
          rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hb
          exact List.mem_of_getLast? hb
        exact (List.nodup_cons.1 (List.nodup_cons.1 hl).2).1 hmem
    · exact absurd (List.of_mem_zip hp).1 (List.nodup_cons.1 hl).1

end ListFacts

/-! ## Finiteness -/

variable {n : ℕ}

theorem pathSet_finite (adj : Fin n → Fin n → Prop) (x y : Fin n) : (pathSet adj x y).Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro l hl
  have h := hl.1.length_le_card
  simpa using h

theorem cycles_finite (adj : Fin n → Fin n → Prop) : (cycles adj).Finite :=
  Set.toFinite _

/-! ## Cycles -/

theorem mem_cycles_iff (R : Fin n → Fin n → Prop) (C : Finset (Fin n × Fin n)) :
    C ∈ cycles R ↔ (∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
      C = (l.zip (l.rotate 1)).toFinset) ∧ ∀ p ∈ C, R p.1 p.2 := by
  constructor
  · rintro ⟨l, hnd, hlen, hR, rfl⟩
    exact ⟨⟨l, hnd, hlen, rfl⟩, fun p hp => hR p (List.mem_toFinset.1 hp)⟩
  · rintro ⟨⟨l, hnd, hlen, rfl⟩, hR⟩
    exact ⟨l, hnd, hlen, fun p hp => hR p (List.mem_toFinset.2 hp), rfl⟩

/-- (i) The cycles avoiding the arc `(a, b)` are the cycles of the reversed digraph avoiding
`(b, a)`. -/
theorem cycles_sdiff_eq (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b)
    (hba : ¬ adj b a) :
    cycles adj \ {C | (a, b) ∈ C} = cycles (reverse adj a b) \ {C | (b, a) ∈ C} := by
  ext C
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_cycles_iff]
  constructor
  · rintro ⟨⟨hshape, hR⟩, hC⟩
    refine ⟨⟨hshape, fun p hp => Or.inl ⟨hR p hp, ?_⟩⟩, fun h => hba (hR _ h)⟩
    rintro ⟨h1, h2⟩
    apply hC
    have : p = (a, b) := Prod.ext h1 h2
    rw [← this]
    exact hp
  · rintro ⟨⟨hshape, hR⟩, hC⟩
    refine ⟨⟨hshape, fun p hp => ?_⟩, fun h => ?_⟩
    · rcases hR p hp with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        apply hC
        have : p = (b, a) := Prod.ext h1 h2
        rw [← this]
        exact hp
    · rcases hR _ h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ⟨rfl, rfl⟩
      · exact hne h1

theorem three_le_length (R : Fin n → Fin n → Prop) (u v : Fin n) (hne : u ≠ v) (hvu : ¬ R v u)
    {l : List (Fin n)} (hl : l ∈ pathSet R v u) : 3 ≤ l.length := by
  obtain ⟨_, hch, hh, hlast⟩ := hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hlast
    exact absurd (hlast.symm.trans hh) hne
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hh hlast
    subst hh
    subst hlast
    exact absurd (List.isChain_pair.1 hch) hvu
  · simp

/-- Closing a path from `v` to `u` into its arc set (path arcs and the arc `(u, v)`) is
injective on the paths from `v` to `u`. -/
theorem injOn_closing (R : Fin n → Fin n → Prop) (u v : Fin n) :
    Set.InjOn (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) (pathSet R v u) := by
  rintro l ⟨hnd, _, hh, hlast⟩ l' ⟨hnd', _, hh', hlast'⟩ heq
  apply eq_of_head_of_zip_tail l l' hnd hnd' (hh.trans hh'.symm)
  intro p
  have hp : p ∈ l.zip (l.rotate 1) ↔ p ∈ l'.zip (l'.rotate 1) := by
    rw [← List.mem_toFinset, ← List.mem_toFinset]
    exact Iff.of_eq (congrArg (p ∈ ·) heq)
  rw [mem_zip_rotate_one hh hlast, mem_zip_rotate_one hh' hlast'] at hp
  constructor
  · intro h
    rcases hp.1 (Or.inl h) with h' | h'
    · exact h'
    · subst h'
      exact absurd rfl (snd_ne_of_mem_zip_tail hnd hh h)
  · intro h
    rcases hp.2 (Or.inl h) with h' | h'
    · exact h'
    · subst h'
      exact absurd rfl (snd_ne_of_mem_zip_tail hnd' hh' h)

/-- (ii) The cycles through the arc `(u, v)` are the closed paths from `v` to `u`. -/
theorem cycles_inter_eq_image (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) :
    cycles R ∩ {C | (u, v) ∈ C} =
      (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) '' pathSet R v u := by
  have hne : u ≠ v := by
    rintro rfl
    exact hvu huv
  ext C
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨l, hnd, -, hR, rfl⟩, huvC⟩
    have huvl : (u, v) ∈ l.zip (l.rotate 1) := List.mem_toFinset.1 huvC
    have hvl : v ∈ l := List.mem_rotate.1 (List.of_mem_zip huvl).2
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hvl
    have hrot : (s ++ v :: t).rotate s.length = v :: t ++ s := List.rotate_append_length_eq _ _
    have hmem : ∀ p, p ∈ (v :: t ++ s).zip ((v :: t ++ s).rotate 1) ↔
        p ∈ (s ++ v :: t).zip ((s ++ v :: t).rotate 1) := by
      intro p
      rw [← hrot]
      exact mem_zip_rotate_rotate _ _ _
    have hnd' : (v :: t ++ s).Nodup := by
      rw [← hrot]
      exact List.nodup_rotate.2 hnd
    have hhead : (v :: t ++ s).head? = some v := rfl
    obtain ⟨w, hw⟩ : ∃ w, (v :: t ++ s).getLast? = some w :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil v (t ++ s))⟩
    have hu : u = w := by
      rcases (mem_zip_rotate_one hhead hw (u, v)).1 ((hmem (u, v)).2 huvl) with h | h
      · exact absurd rfl (snd_ne_of_mem_zip_tail hnd' hhead h)
      · exact (Prod.ext_iff.1 h).1
    subst hu
    refine ⟨v :: t ++ s, ⟨hnd', ?_, hhead, hw⟩, ?_⟩
    · rw [isChain_iff_forall_zip_tail]
      intro p hp
      exact hR p ((hmem p).1 ((mem_zip_rotate_one hhead hw p).2 (Or.inl hp)))
    · ext p
      simp only [List.mem_toFinset]
      exact hmem p
  · rintro ⟨l, hl, rfl⟩
    have hl3 := three_le_length R u v hne hvu hl
    obtain ⟨hnd, hch, hh, hlast⟩ := hl
    refine ⟨⟨l, hnd, hl3, fun p hp => ?_, rfl⟩, ?_⟩
    · rcases (mem_zip_rotate_one hh hlast p).1 hp with h | h
      · exact (isChain_iff_forall_zip_tail R l).1 hch p h
      · subst h
        exact huv
    · exact List.mem_toFinset.2 ((mem_zip_rotate_one hh hlast (u, v)).2 (Or.inr rfl))

theorem ncard_cycles_inter (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) : (cycles R ∩ {C | (u, v) ∈ C}).ncard = pathCount R v u := by
  rw [cycles_inter_eq_image R u v huv hvu, (injOn_closing R u v).ncard_image]
  rfl

/-- (iii) The paths from `a` to `b` after reversing `a -> b` are the paths from `a` to `b` other
than the single arc. -/
theorem pathSet_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b) :
    pathSet (reverse adj a b) a b = pathSet adj a b \ {[a, b]} := by
  ext l
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnd, hch, hh, hlast⟩
    have hch' : l.IsChain adj := by
      rw [isChain_iff_forall_zip_tail] at hch ⊢
      intro p hp
      rcases hch p hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (snd_ne_of_mem_zip_tail hnd hh hp)
    refine ⟨⟨hnd, hch', hh, hlast⟩, ?_⟩
    rintro rfl
    rcases List.isChain_pair.1 hch with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ⟨rfl, rfl⟩
    · exact hne h1
  · rintro ⟨⟨hnd, hch, hh, hlast⟩, hne2⟩
    refine ⟨hnd, ?_, hh, hlast⟩
    rw [isChain_iff_forall_zip_tail] at hch ⊢
    intro p hp
    refine Or.inl ⟨hch p hp, ?_⟩
    rintro ⟨h1, h2⟩
    apply hne2
    have : p = (a, b) := Prod.ext h1 h2
    rw [this] at hp
    exact eq_pair_of_mem_zip_tail hnd hh hlast hp

theorem pair_mem_pathSet (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : [a, b] ∈ pathSet adj a b := by
  refine ⟨?_, List.isChain_pair.2 hab, rfl, rfl⟩
  simp [hne]

theorem one_le_pathCount (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i) (a b : Fin n)
    (hab : adj a b) : 1 ≤ pathCount adj a b := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact Nat.one_le_iff_ne_zero.2
    ((Set.ncard_pos (pathSet_finite adj a b)).2 ⟨_, pair_mem_pathSet adj a b hab hne⟩).ne'

theorem pathCount_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : pathCount (reverse adj a b) a b = pathCount adj a b - 1 := by
  rw [pathCount, pathSet_reverse adj a b hne,
    Set.ncard_sdiff_singleton_of_mem (pair_mem_pathSet adj a b hab hne)]
  rfl

/-! ## The gain identity -/

/-- The gain identity for any digraph and any arc `a -> b` whose reverse `b -> a` is not an arc:
the cycles through `a -> b` match the paths from `b` to `a`, and after the reversal the cycles
through `b -> a` match the paths from `a` to `b` other than the single arc. -/
theorem gain_identity_of_not_adj {n : ℕ} (adj : Fin n → Fin n → Prop) (a b : Fin n)
    (hab : adj a b) (hba : ¬ adj b a) :
    (cycles adj).ncard + (pathCount adj a b - 1) =
      (cycles (reverse adj a b)).ncard + pathCount adj b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact hba hab
  have hRba : reverse adj a b b a := Or.inr ⟨rfl, rfl⟩
  have hRab : ¬ reverse adj a b a b := by
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h ⟨rfl, rfl⟩
    · exact hne h
  have hA := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles adj) {C | (a, b) ∈ C}
    (cycles_finite adj)
  have hB := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles (reverse adj a b)) {C | (b, a) ∈ C}
    (cycles_finite _)
  rw [ncard_cycles_inter adj a b hab hba] at hA
  rw [ncard_cycles_inter (reverse adj a b) b a hRba hRab, pathCount_reverse adj a b hab hne,
    ← cycles_sdiff_eq adj a b hne hba] at hB
  omega

/-- The gain identity: reversing the arc `a -> b` of a tournament, the number of cycles plus the
number of paths of length at least two from `a` to `b` equals the new number of cycles plus the
number of paths from `b` to `a`. -/
theorem gain_identity {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    (cycles adj).ncard + (pathCount adj a b - 1) =
      (cycles (reverse adj a b)).ncard + pathCount adj b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact gain_identity_of_not_adj adj a b hab ((htour a b hne).1 hab)

/-- If there are at most as many paths from `a` to `b` as from `b` to `a`, reversing `a -> b`
decreases the number of cycles. -/
theorem decrease_of_paths {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b)
    (hle : pathCount adj a b ≤ pathCount adj b a) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  have h := gain_identity adj hirr htour a b hab
  have h1 := one_le_pathCount adj hirr a b hab
  omega

/-- The reversal of `a -> b` decreases the number of cycles exactly when there are at most as
many paths from `a` to `b` as from `b` to `a`. -/
theorem decrease_iff {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard ↔
      pathCount adj a b ≤ pathCount adj b a := by
  have h := gain_identity adj hirr htour a b hab
  have h1 := one_le_pathCount adj hirr a b hab
  constructor
  · intro h2
    omega
  · intro h2
    omega

/-- The gain identity over the integers. -/
theorem gain_identity_int {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    ((cycles adj).ncard : ℤ) - (cycles (reverse adj a b)).ncard =
      (pathCount adj b a : ℤ) - pathCount adj a b + 1 := by
  have h := gain_identity adj hirr htour a b hab
  have h1 := one_le_pathCount adj hirr a b hab
  omega

end OMA.AdamBridge
