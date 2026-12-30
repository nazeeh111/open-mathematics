import Direct.SweepPath

/-! A reference prime leaves at most one interval of exceptional data. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

/-- Every data name active at an interval-related section belongs to one small set. -/
def Narrow (f : Finset I → Prop) (C : Finset I) (w : ℕ) : Prop :=
  ∀ A ⊆ C, Live f C A → ∃ S : Finset I, S.card ≤ w ∧
    ∀ B ⊆ C, Related f C A B → ∀ i, Essential f C B i → i ∈ S

def menu (f : Finset I → Prop) (P Q : Finset I) (i : I) : Finset (Finset I) :=
  insert {i} (insert P (blocks f P Q))

def miss (f : Finset I → Prop) (C P Q : Finset I) (i : I) : Prop :=
  ¬∃ B ∈ menu f P Q i, Dense C B

theorem prime_uses {i : I} (p : Prime f P) (m : i ∈ P) (data : i ∉ C) :
    Essential f C (P ∩ C) i := by
  have eq : (P ∩ C) ∪ ((P \ C).erase i) = P.erase i := by
    ext j
    by_cases h : j = i
    · simp [h,data]
    · simp [h]
      tauto
  refine ⟨data, (P \ C).erase i, ?_, by simp, ?_, ?_⟩
  · exact disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_erase.mp h).2).2
  · rw [eq]
    exact p.loss m
  · rw [insert_erase (mem_sdiff.mpr ⟨m,data⟩), decomposition]
    exact p.1

theorem dense_if_pure (t : P.Nonempty) (pure : P ⊆ C) : Dense C P :=
  ⟨t,by rw [inter_eq_left.mpr pure]; omega⟩

theorem missed {i : I} (inc : Monotone f) (p : Prime f P) (t : P.Nonempty)
    (q : Prime f Q) (a : i ∈ Q) (m : miss f C P Q i) :
    Live f C (P ∩ C) ∧ Related f C (P ∩ C) (Q ∩ C) ∧ Essential f C (Q ∩ C) i := by
  have mixed : ¬P ⊆ C := fun pure =>
    m ⟨P,mem_insert_of_mem (mem_insert_self _ _),dense_if_pure t pure⟩
  have data : i ∉ C := fun x =>
    m ⟨{i},mem_insert_self _ _,dense_if_pure (singleton_nonempty i) (singleton_subset_iff.mpr x)⟩
  have live := prime_live inc p mixed
  refine ⟨live,?_,prime_uses q a data⟩
  by_cases e : P = Q
  · subst Q
    exact .start inter_subset_left subset_union_left live
  exact (sweep (C := C) inc p q e).resolve_left fun ⟨B,b,d⟩ =>
    m ⟨B,mem_insert_of_mem (mem_insert_of_mem b),d⟩

theorem misses {w : ℕ} {L : Finset I} (inc : Monotone f) (cap : Narrow f C w)
    (p : Prime f P) (t : P.Nonempty) (q : I → Finset I)
    (witness : ∀ i ∈ L, Prime f (q i) ∧ i ∈ q i) :
    (L.filter fun i => miss f C P (q i) i).card ≤ w := by
  let T := L.filter fun i => miss f C P (q i) i
  by_cases n : T.Nonempty
  · have each (j : I) (a : j ∈ T) : Live f C (P ∩ C) ∧
        Related f C (P ∩ C) (q j ∩ C) ∧ Essential f C (q j ∩ C) j := by
      obtain ⟨b,z⟩ := mem_filter.mp a
      exact missed inc p t (witness j b).1 (witness j b).2 z
    obtain ⟨j,a⟩ := n
    obtain ⟨S,b,h⟩ := cap _ inter_subset_right (each j a).1
    have sub : T ⊆ S := fun i m =>
      h _ inter_subset_right (each i m).2.1 _ (each i m).2.2
    exact (card_le_card sub).trans b
  change T.card ≤ w
  simp [not_nonempty_iff_eq_empty.mp n]

theorem add_block {t : ℕ} {F : Finset (Finset I)} (A : Finset I) :
    (layer (insert A F) t).card ≤ (layer F t).card + 1 := by
  have sub : layer (insert A F) t ⊆ insert A (layer F t) := by
    intro B b
    obtain ⟨m,x⟩ := mem_filter.mp b
    rcases mem_insert.mp m with e | a
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_filter.mpr ⟨a,x⟩)
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem at_most_four (p : Prime f P) (Q : Finset I) (i : I) (t : ℕ) :
    (layer (menu f P Q i) t).card ≤ 4 :=
  (add_block {i}).trans (Nat.succ_le_succ
    ((add_block P).trans (Nat.succ_le_succ (small p Q t))))

end Direct.Sweep
