import Direct.SweepGrid

/-! Cardinality control for the computed list. Each size occurs at most twice. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

variable {F : Finset (Finset I)} {t : ℕ}

def parts (F : Finset (Finset I)) (U V X : Finset I) :=
  (route F U V).image fun R => R ∩ X

def offer (F : Finset (Finset I)) (U V : Finset I) :=
  (parts F U V U ∪ parts F U V V).erase ∅

def layer (F : Finset (Finset I)) (t : ℕ) := F.filter fun X => X.card = t

theorem unique_part (h : F.Nonempty) (U V : Finset I) (a : A = U ∨ A = V) (t : ℕ) :
    (layer (parts F U V A) t).card ≤ 1 := by
  apply card_le_one.mpr
  intro Y y Z z
  obtain ⟨my,ey⟩ := mem_filter.mp y
  obtain ⟨mz,ez⟩ := mem_filter.mp z
  obtain ⟨R, mr, rfl⟩ := mem_image.mp my
  obtain ⟨S, ms, rfl⟩ := mem_image.mp mz
  have e := ey.trans ez.symm
  have same : R = S := by
    apply distinct_counts h mr ms
    rcases a with rfl|rfl
    · exact .inl e
    · exact .inr e
  rw [same]

theorem two_per_size (h : F.Nonempty) (U V : Finset I) (t : ℕ) :
    (layer (offer F U V) t).card ≤ 2 := by
  have sub : layer (offer F U V) t ⊆
      layer (parts F U V U) t ∪ layer (parts F U V V) t := by
    intro B m
    obtain ⟨mo,e⟩ := mem_filter.mp m
    rcases mem_union.mp (mem_erase.mp mo).2 with x|x
    · exact mem_union_left _ (mem_filter.mpr ⟨x,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨x,e⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (unique_part h U V (.inl rfl) t) (unique_part h U V (.inr rfl) t)))

theorem both_light (no : ¬∃ B ∈ offer F U V, Dense C B) (m : R ∈ route F U V) :
    ¬Dense C (R ∩ U) ∧ ¬Dense C (R ∩ V) := by
  constructor
  · exact fun d => no ⟨_, mem_erase.mpr ⟨d.1.ne_empty, mem_union_left _
      (mem_image.mpr ⟨R,m,rfl⟩)⟩, d⟩
  · exact fun d => no ⟨_, mem_erase.mpr ⟨d.1.ne_empty, mem_union_right _
      (mem_image.mpr ⟨R,m,rfl⟩)⟩, d⟩

end Direct.Sweep
