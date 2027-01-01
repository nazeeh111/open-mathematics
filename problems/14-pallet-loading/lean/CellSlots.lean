import CellVirtual
import CellCoverage

/-!
A short virtual line cannot have two intervals of the same length
in one starting residue. At the larger of the two bottoms, both
interior rectangles of a putative duplicated slot would appear in
that virtual line. This derives slot uniqueness from the physical data.
-/
namespace PalletLoading.Cells

def pieceKey (a b : ℕ) (e : Piece) := (e.kind,e.start % other a b e.kind)

def Separate (a b : ℕ) (e f : Piece) := pieceKey a b e ≠ pieceKey a b f

theorem Line.separated {a b p q : ℕ} {s : List Piece}
    (cop : a.Coprime b) (bound : q < a*b) (line : Line a b p q s) :
    List.Pairwise (Separate a b) s := by
  induction line with
  | nil => exact .nil
  | cons e tail ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih bound⟩
    intro f hf same
    have pair := Prod.mk.inj same
    have eq := pair.2
    rw [←pair.1] at eq
    exact Line.separate cop bound tail hf eq

namespace Section

variable {a b W H x y : ℕ} {F : Frame}

def slotKey (a b : ℕ) (t : Inner) :=
  (t.kind,t.originX % other a b t.kind,t.originY % width a b t.kind)

theorem visible_separate (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F) (hy : y < H) :
    List.Pairwise (Separate a b) (visible a b y F.inside) := by
  by_cases blank : Blank a b y F
  · have nil := virtual_blank pa pb cop sy h hy blank
    simp only [items,List.append_eq_nil_iff] at nil
    rw [nil.1.1]
    exact .nil
  obtain ⟨_,perm,line⟩ := virtual_line pa pb cop sy h hy blank
  have sep := line.separated cop ((Nat.sub_le _ _).trans_lt sx)
  have allP : List.Pairwise (Separate a b) (items a b H y F) :=
    (perm.pairwise_iff (fun h => Ne.symm h)).mpr sep
  exact (List.pairwise_append.mp (List.pairwise_append.mp allP).1).1

private theorem filter_pair {α : Type*} {s : List α} {test : α → Bool} {r : α → α → Prop}
    (h : List.Pairwise r (s.filter test)) :
    List.Pairwise (fun i j => test i = true → test j = true → r i j) s := by
  induction s with
  | nil => exact .nil
  | cons t s ih =>
    by_cases e : test t = true
    · rw [List.filter_cons,if_pos e,List.pairwise_cons] at h
      exact .cons (fun u hu _ yes => h.1 u (List.mem_filter.mpr ⟨hu,yes⟩)) (ih h.2)
    · rw [List.filter_cons,if_neg e] at h
      exact .cons (fun _ _ bad => False.elim (e bad)) (ih h)

theorem no_repeated_slot (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F) :
    List.Pairwise (fun t u => slotKey a b t ≠ slotKey a b u) F.inside := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt eq
  let e := F.inside[i]
  let f := F.inside[j]
  have he : e ∈ F.inside := List.getElem_mem hi
  have hf : f ∈ F.inside := List.getElem_mem hj
  change slotKey a b e = slotKey a b f at eq
  have kinds := (Prod.mk.inj eq).1
  obtain ⟨left,bottom⟩ := Prod.mk.inj (Prod.mk.inj eq).2
  rw [←kinds] at left bottom
  have high (t : Inner) (ht : t ∈ F.inside) : t.originY < H := by
    have pos : 0 < other a b t.kind := by cases t.kind; exact pa; exact pb
    have fit := (h.inside t ht).2
    omega
  let y := max e.originY f.originY
  have yH : y < H := max_lt (high e he) (high f hf)
  have reachE : hit (width a b e.kind) y e.originY = 1 := by
    apply if_pos
    refine ⟨le_max_left _ _,?_⟩
    rcases Nat.le_total e.originY f.originY with t|t
    · rw [show y = f.originY from max_eq_right t]; exact bottom
    · rw [show y = e.originY from max_eq_left t]
  have reachF : hit (width a b f.kind) y f.originY = 1 := by
    apply if_pos
    refine ⟨le_max_right _ _,?_⟩
    rw [←kinds]
    rcases Nat.le_total e.originY f.originY with t|t
    · rw [show y = f.originY from max_eq_right t]
    · rw [show y = e.originY from max_eq_left t]; exact bottom.symm
  have sep := visible_separate pa pb cop sx sy h yH
  rw [visible,selected,List.pairwise_map] at sep
  have pairs := List.pairwise_iff_getElem.mp (filter_pair sep)
  have ne := pairs i j hi hj lt (beq_iff_eq.mpr reachE) (beq_iff_eq.mpr reachF)
  apply ne
  change pieceKey a b e.foot = pieceKey a b f.foot
  simp only [pieceKey,Inner.foot,kinds]
  rw [kinds] at left
  exact Prod.ext rfl left

end Section
end PalletLoading.Cells
