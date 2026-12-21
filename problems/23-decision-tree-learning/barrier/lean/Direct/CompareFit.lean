import Direct.CompareMeans

/-! The finite dynamic program with one best representative per state. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

abbrev Weights (I : Type) := Pattern I → Bool → ℕ
abbrev Table (I : Type) := Pattern I → ℕ → DT I

def value (w : Weights I) (P : Pattern I) : DT I → ℕ
  | .leaf b => w P b
  | .ask i l r => value w (insert (i,false) P) l + value w (insert (i,true) P) r

def fork (F : Table I) (P : Pattern I) (b : ℕ) (c : I × ℕ) : DT I :=
  .ask c.1 (F (insert (c.1,false) P) c.2) (F (insert (c.1,true) P) (b-c.2))

variable [Fintype I]

def options (D : Family I) (F : Table I) (P : Pattern I) (b : ℕ) : Finset (DT I) :=
  insert (.leaf false) (insert (.leaf true)
    ((((univ : Finset I) ×ˢ range b).filter
      (fun z => D P ∧ (∀ x, (z.1,x) ∉ P) ∧ 0 < z.2)).image (fork F P b)))

theorem leaf_option (D : Family I) (F : Table I) (P : Pattern I) (b : ℕ) (x : Bool) :
    (.leaf x : DT I) ∈ options D F P b := by
  cases x
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_insert_self _ _)

theorem fork_option (D : Family I) (F : Table I) (P : Pattern I) (b : ℕ) (i : I)
    (ok : D P) (fresh : ∀ x, (i,x) ∉ P) (a : ℕ) (pos : 0 < a) (lt : a < b) :
    fork F P b (i,a) ∈ options D F P b := by
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  exact mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr lt⟩,ok,fresh,pos⟩)

def selectBest (D : Family I) (w : Weights I) (F : Table I)
    (P : Pattern I) (b : ℕ) : DT I :=
  Classical.choose (exists_min_image (options D F P b) (value w P)
    ⟨_,leaf_option _ _ _ _ false⟩)

theorem specification (D : Family I) (w : Weights I) (F : Table I)
    (P : Pattern I) (b : ℕ) :
    selectBest D w F P b ∈ options D F P b ∧
    ∀ t ∈ options D F P b, value w P (selectBest D w F P b) ≤ value w P t :=
  Classical.choose_spec (exists_min_image (options D F P b) (value w P)
    ⟨_,leaf_option _ _ _ _ false⟩)

/-- One round uses one representative from each pair of child states.
The fuel can be taken equal to the leaf budget. -/
def solve (D : Family I) (w : Weights I) : ℕ → Table I
  | 0 => fun _ _ => .leaf false
  | d+1 => selectBest D w (solve D w d)

theorem step (D : Family I) (w : Weights I) (d : ℕ)
    (P : Pattern I) (b : ℕ) :
    solve D w (d+1) P b ∈ options D (solve D w d) P b ∧
    ∀ t ∈ options D (solve D w d) P b, value w P (solve D w (d+1) P b) ≤ value w P t :=
  specification _ _ _ _ _

end Direct.Compare
