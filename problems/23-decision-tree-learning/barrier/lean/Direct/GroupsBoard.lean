import Direct.GroupsLink

/-!
Rows indexed by R each need one high entry. The additional row indexed
by none is the core. Some row, possibly the core, must be entirely high.
-/
open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

abbrev Cell (R J : Type) := Option R × J

variable {R J A : Type}

def rule (x : Finset (Cell R J)) : Prop :=
  (∀ i : R, ∃ j : J, (some i, j) ∈ x) ∧
  ∃ a : Option R, ∀ j : J, (a,j) ∈ x

theorem rule_increasing : Monotone (rule (R := R) (J := J)) := by
  rintro x y sub ⟨part, a, full⟩
  exact ⟨fun i => (part i).imp fun _ h => sub h, a, fun j => sub (full j)⟩

def choose (row : A → Option R) (j : A → J) (s : Finset A) : Finset (Cell R J) :=
  s.image (fun a => (row a, j a))

variable [Fintype J]

def allOf (a : Option R) : Finset (Cell R J) :=
  univ.image (fun j => (a, j))

@[simp] theorem mem_allOf {a b : Option R} {j : J} :
    (b,j) ∈ allOf a ↔ a = b := by
  simp [allOf]

@[simp] theorem size_allOf (a : Option R) :
    (allOf a (J := J)).card = Fintype.card J := by
  rw [allOf, card_image_of_injective _ (by intro x y eq; exact congrArg Prod.snd eq)]
  exact card_univ

variable [Fintype R]

def standards (j : J) : Finset (Cell R J) :=
  allOf none ∪ choose some (fun _ => j) univ

@[simp] theorem core_mem (j l : J) : ((none : Option R), l) ∈ standards j := by
  simp [standards]

@[simp] theorem row_mem (j l : J) (i : R) :
    (some i,l) ∈ standards j ↔ j = l := by
  simp [standards, choose]

theorem standards_size (j : J) :
    (standards j (R := R)).card = Fintype.card J + Fintype.card R := by
  rw [standards, card_union_of_disjoint, size_allOf]
  · rw [choose, card_image_of_injective, card_univ]
    intro x y eq
    exact Option.some.inj (congrArg Prod.fst eq)
  · rw [disjoint_left]
    rintro ⟨a,l⟩ h k
    obtain rfl := mem_allOf.mp h
    simp [choose] at k

end Direct.Groups
