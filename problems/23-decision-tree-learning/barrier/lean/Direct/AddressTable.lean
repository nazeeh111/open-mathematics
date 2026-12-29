import Direct.AddressEndpoints

/-!
# Checking a candidate support from extreme completions
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

def Gap (f : Finset I → Prop) (U R : Finset I) : Prop :=
  ∃ L ⊆ R, ¬f L ∧ f (L ∪ (U \ R))

theorem support_agree (h : Supports f X) (a : P ∩ X = Y ∩ X) :
    f P ↔ f Y := by
  calc
    f P ↔ f (P ∩ X) := h P
    _ ↔ f (Y ∩ X) := by rw [a]
    _ ↔ f Y := (h Y).symm

/-- Agreement of the two extreme completions at every current row
certifies the entire truth table. -/
theorem closed {R : Finset I} (inc : Monotone f) (used : Supports f U)
    (ng : ¬ Gap f U R) : Supports f R := by
  intro X
  refine ⟨fun h => ?_,inc inter_subset_left⟩
  by_contra a
  apply ng
  refine ⟨X ∩ R,inter_subset_right,a,inc ?_ ((used X).mp h)⟩
  intro y hy
  obtain ⟨l,r⟩ := mem_inter.mp hy
  by_cases t : y ∈ R
  · exact mem_union_left _ (mem_inter.mpr ⟨l,t⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨r,t⟩)

def Needed (f : Finset I → Prop) (U R : Finset I) (i : I) : Prop :=
  i ∈ U \ R ∧ ∃ Y, ¬f Y ∧ f (insert i Y)

theorem Needed.must {R : Finset I} (h : Needed f U R i) (s : Supports f X) : i ∈ X := by
  obtain ⟨_,Y,z,a⟩ := h
  by_contra missing
  apply z
  refine (support_agree s (P := insert i Y) ?_).mp a
  ext j
  by_cases e : j = i
  · simp [e,missing]
  · simp [e]

/-- A positive completion minimal among those extending a failing row
contains a fresh pivotal bit. -/
theorem Gap.more {R : Finset I} (h : Gap f U R) :
    ∃ i, Needed f U R i := by
  obtain ⟨L,_,neg,pos⟩ := h
  have a : (fun Y => f (L ∪ Y)) (U \ R) := pos
  obtain ⟨D,b,p⟩ := shrink (f := fun Y => f (L ∪ Y)) (S := U \ R) a
  have ne : D.Nonempty := by
    by_contra empty
    have e := not_nonempty_iff_eq_empty.mp empty
    subst D
    exact neg (by simpa using p.1)
  obtain ⟨i,d⟩ := ne
  refine ⟨i,b d,L ∪ D.erase i,p.loss d,?_⟩
  have e : insert i (L ∪ D.erase i) = L ∪ D := by
    ext j
    by_cases h : j = i
    · simp [h,d]
    · simp [h]
  rw [e]
  exact p.1

def table (f : Finset I → Prop) (U : Finset I) : ℕ → Finset I → Option (Finset I)
| 0,R => if Gap f U R then none else some R
| m+1,R => if h : Gap f U R then table f U m (insert h.more.choose R) else some R

theorem table_ok {R S : Finset I} {m : ℕ} (inc : Monotone f) (used : Supports f U)
    (sub : R ⊆ U) (result : table f U m R = some S) :
    S ⊆ U ∧ S.card ≤ R.card + m ∧ Supports f S := by
  induction m generalizing R with
  | zero =>
    rw [table] at result
    split at result
    · contradiction
    · cases result
      exact ⟨sub,by simp,closed inc used ‹_›⟩
  | succ m ih =>
    rw [table] at result
    split at result
    · rename_i h
      obtain ⟨u,n⟩ := mem_sdiff.mp h.more.choose_spec.1
      have bound := insert_subset u sub
      obtain ⟨a,g,s⟩ := ih bound result
      rw [card_insert_of_not_mem n] at g
      exact ⟨a,by omega,s⟩
    · cases result
      exact ⟨sub,Nat.le_add_right _ _,closed inc used ‹_›⟩

theorem table_success {R S : Finset I} {m : ℕ} (support : Supports f S)
    (sub : R ⊆ S) (size : S.card ≤ R.card + m) :
    ∃ V, table f U m R = some V := by
  induction m generalizing R with
  | zero =>
    have e := eq_of_subset_of_card_le sub (by simpa using size)
    subst R
    have ng : ¬Gap f U S := by
      intro h
      obtain ⟨i,w⟩ := h.more
      exact (mem_sdiff.mp w.1).2 (w.must support)
    exact ⟨S,by rw [table,if_neg ng]⟩
  | succ m ih =>
    rw [table]
    split
    · rename_i h
      have s := h.more.choose_spec
      apply ih (insert_subset (s.must support) sub)
      rw [card_insert_of_not_mem (mem_sdiff.mp s.1).2]
      omega
    · exact ⟨_,rfl⟩

theorem table_miss {m : ℕ} (noneFound : table f U m ∅ = none) : ¬Fits f U m := by
  rintro ⟨S,_,k,h⟩
  obtain ⟨V,e⟩ := table_success (U := U) (m := m) h (empty_subset _) (by simpa using k)
  rw [noneFound] at e
  contradiction

end Direct.Address
