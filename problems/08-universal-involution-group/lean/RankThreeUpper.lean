import RankThreeChecked

namespace UniversalInvolutionGroup.RankThreeUpper
open CayleyTableUpper CayleyPaths RankThreeData

theorem checked : Checked table := by
  intro u hu s
  have h := List.all_eq_true.mp certificate u (List.mem_range.mpr hu)
  simp only [rowOK, Bool.and_eq_true] at h
  match s with
  | 0 => exact h.1.1
  | 1 => exact h.1.2
  | 2 => exact h.2

theorem cover (x : Universal 3) : x ∈ normalForms table :=
  mem_normalForms table checked (sound _) (by decide) (by decide) x

theorem cover_length : (normalForms table).length = 2048 := normalForms_length table

/-- Follow the certificate table from vertex u. -/
def follow (u : Nat) : List (Fin 3) → Nat
  | [] => u
  | s :: rest => follow (table.next u s) rest

theorem follows (M : Model 3 A) (u : Nat) (hu : u < 2048) (word : List (Fin 3)) :
    walk M (value M table u) word = value M table (follow u word) := by
  induction word generalizing u with
  | nil => rfl
  | cons s rest ih =>
    have hc := checked u hu s
    unfold checkEdge at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [walk, edge_sound M table checked (sound M) u hu s]
    exact ih _ hc.1

theorem word_eq (M : Model 3 A) (left right : List (Fin 3))
    (same : follow 0 left = follow 0 right) : walk M M.one left = walk M M.one right := by
  have hl := follows M 0 (by decide) left
  have hr := follows M 0 (by decide) right
  have hroot : value M table 0 = M.one := by
    change walk M M.one (table.rep 0) = M.one
    have h : table.rep 0 = [] := by decide
    rw [h]; rfl
  rw [hroot, same] at hl
  rw [hroot] at hr
  exact hl.trans hr.symm

end UniversalInvolutionGroup.RankThreeUpper
