import DiskWords

/-! Reading words on a fixed outline. -/
namespace Morgan.DiskWords
open Disk Sweep

inductive Arc (o : Outline) : Nat → Nat → Word → Prop where
  | nil {i} (mx : i ≤ o.size) : Arc o i i []
  | cell {i j w c} (val : o.atom i = c) (tail : Arc o (i+1) j w) : Arc o i j (c::w)

variable {o : Outline} {i j k c : Nat} {w x y : Word} {s : Int}

theorem Arc.length (a : Arc o i j w) : i + w.length = j := by
  induction a <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem Arc.bound (a : Arc o i j w) : j ≤ o.size := by
  induction a <;> assumption

theorem Arc.le (a : Arc o i j w) : i ≤ j := by have := a.length; omega

theorem Arc.lt (a : Arc o i j w) (h : Cap w s) : i < j := by
  have := a.length; obtain ⟨_,_,_⟩ := h.bounds; omega

theorem Arc.revlt (a : Arc o i j w.reverse) (h : Cap w s) : i < j := by
  have l := a.length; rw [List.length_reverse] at l; obtain ⟨_,_,_⟩ := h.bounds; omega

theorem Arc.split (a : Arc o i j (x++y)) : ∃ z, Arc o i z x ∧ Arc o z j y := by
  induction x generalizing i with
  | nil => exact ⟨i,.nil (Nat.le_trans a.le a.bound),a⟩
  | cons c x ih =>
    cases a with
    | cell v t =>
      obtain ⟨z,l,r⟩ := ih t
      exact ⟨z,.cell v l,r⟩

theorem Arc.head (a : Arc o i j (c::w)) : o.atom i = c ∧ Arc o (i+1) j w := by
  cases a; exact ⟨by assumption,by assumption⟩

theorem Arc.last (a : Arc o i j (w++[c])) :
    ∃ z, j = z+1 ∧ Arc o i z w ∧ o.atom z = c := by
  obtain ⟨z,l,r⟩ := a.split
  exact ⟨z,r.length.symm,l,r.head.1⟩

theorem Arc.mid (a : Arc o i j (x++c::y)) :
    ∃ z, Arc o i z x ∧ o.atom z = c ∧ Arc o (z+1) j y := by
  obtain ⟨z,l,r⟩ := a.split
  exact ⟨z,l,r.head⟩

theorem Arc.cat (a : Arc o i j x) (b : Arc o j k y) : Arc o i k (x++y) := by
  induction a with
  | nil => exact b
  | cell v _ ih => exact .cell v (ih b)

theorem Arc.span (a : Arc o i j w) (h : o.pos i ≠ o.pos j) : Span o i j :=
  ⟨Nat.lt_of_le_of_ne a.le (fun e => h (congrArg o.pos e)),a.bound,h⟩

def contour (o : Outline) := (List.range o.size).map o.atom

theorem arc_all (o : Outline) : Arc o 0 o.size (contour o) := by
  have aux (n i : Nat) (h : i+n = o.size) : Arc o i o.size ((List.range' i n).map o.atom) := by
    induction n generalizing i with
    | zero => simp at h; subst i; exact .nil (Nat.le_refl _)
    | succ n ih =>
      rw [List.range'_succ,List.map_cons]
      exact .cell rfl (ih (i+1) (by omega))
  rw [contour,List.range_eq_range']
  exact aux _ _ (Nat.zero_add _)

end Morgan.DiskWords
