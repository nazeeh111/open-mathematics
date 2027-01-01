import RowExtension

/-!
# From distinct ranks to a permutation of all layer positions

The shared sheet definition allows gaps between integer ranks.
Replace a rank by the number of cells below it. Every comparison is
preserved. The new ranks fill the entire range from zero to area minus
one. The proof works for every height, and uses only the physical
definition of a sheet.
-/
namespace ThreeRows.Rectangles

/-- The stack uses each position exactly once, from bottom to top. -/
structure PermutationStack (m : Sheet) (w : Layers) : Prop extends Valid m w where
  bounded : ∀ x, Inside m x → w x < m.height * m.width
  full : ∀ i, i < m.height * m.width → ∃ x, Inside m x ∧ w x = i

namespace Compression
variable {m : Sheet} {w : Layers} {x y : Point}

def cell (m : Sheet) (i : Nat) : Point := ⟨i/m.width,i%m.width⟩
def cells (m : Sheet) := (List.range (m.height*m.width)).map (cell m)

theorem length (m : Sheet) : (cells m).length=m.height*m.width := by
  simp [cells]

theorem on_sheet : x ∈ cells m ↔ Inside m x := by
  rw [cells,List.mem_map]
  constructor
  · rintro ⟨i,a,rfl⟩
    have l := List.mem_range.mp a
    have h : 0<m.width := by
      apply Classical.byContradiction
      intro b
      rw [show m.width=0 by omega,Nat.mul_zero] at l
      omega
    exact ⟨(Nat.div_lt_iff_lt_mul h).mpr l,Nat.mod_lt i h⟩
  rintro ⟨a,b⟩
  have h := Nat.lt_of_le_of_lt (Nat.zero_le _) b
  refine ⟨x.col+x.row*m.width,List.mem_range.mpr ?_,?_⟩
  · have t := Nat.mul_le_mul_right m.width (show x.row+1≤m.height from a)
    rw [Nat.succ_mul] at t
    omega
  rw [cell,Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt b,Nat.zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b]

theorem once (m : Sheet) : (cells m).Nodup := by
  rw [cells,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_range)
  intro i j _ _ d h
  obtain ⟨a,b⟩ := Point.mk.inj h
  have e := Nat.div_add_mod i m.width
  rw [a,b,Nat.div_add_mod] at e
  exact d e.symm

/-- A strict inclusion of two filters makes the first list shorter. -/
private theorem shorter {xs : List Point} {p q : Point → Bool} (le : ∀ x, p x → q x)
    (x : Point) (member : x ∈ xs) (yes : q x) (no : ¬p x) :
    (xs.filter p).length < (xs.filter q).length := by
  have cut : (xs.filter q).filter p=xs.filter p := by
    rw [List.filter_filter]
    have eq : (fun a => p a && q a)=p := by
      funext a
      cases h : p a
      · rfl
      simp [le a h]
    rw [eq]
  have u := List.length_filter_le p (xs.filter q)
  have v : ((xs.filter q).filter p).length ≠ (xs.filter q).length :=
    fun e => no (List.length_filter_eq_length_iff.mp e _ (List.mem_filter.mpr ⟨member,yes⟩))
  rw [cut] at u v
  omega

def rank (m : Sheet) (w : Layers) : Layers := fun x =>
  ((cells m).filter fun a => decide (w a<w x)).length

theorem below (i : Inside m x) (a : w x<w y) : rank m w x<rank m w y := by
  unfold rank
  refine shorter ?_ x (on_sheet.mpr i) (by simpa using a) (by simp)
  intro b h
  exact decide_eq_true (Nat.lt_trans (of_decide_eq_true h) a)

theorem compare (i : Inside m x) (j : Inside m y) :
    rank m w x<rank m w y ↔ w x<w y := by
  refine ⟨fun e => ?_,below i⟩
  by_cases t : w x=w y
  · have s : rank m w x=rank m w y := by unfold rank;rw [t]
    omega
  by_cases h : w x<w y
  · exact h
  exact False.elim (Nat.lt_asymm e (below j (by omega)))

theorem bound (i : Inside m x) (w : Layers) : rank m w x<m.height*m.width := by
  let p : Point → Bool := fun a => decide (w a<w x)
  have z : ((cells m).filter p).length ≠ (cells m).length := by
    intro e
    have a := List.length_filter_eq_length_iff.mp e x (on_sheet.mpr i)
    simp [p] at a
  rw [← length]
  exact Nat.lt_of_le_of_ne (List.length_filter_le p _) z

theorem preserve (h : Valid m w) : Valid m (rank m w) := by
  constructor
  · intro x y i j a
    apply h.unique _ _ i j
    have s := compare (w:=w) i j
    have t := compare (w:=w) j i
    omega
  · intro x y p e
    exact below (inside_edge e).1 (h.rises _ _ _ e)
  intro x y u v p a b c
  obtain ⟨i,j⟩ := inside_edge a
  obtain ⟨r,s⟩ := inside_edge b
  exact h.pages _ _ _ _ _ a b ⟨(compare i r).mp c.1,(compare r j).mp c.2.1,
    (compare j s).mp c.2.2⟩

private theorem capacity {xs ys : List Nat} (d : xs.Nodup)
    (inc : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp d
    have m := inc a (by simp)
    have t := ih (ys:=ys.erase a) k (by
      intro x h
      have u : x≠a := fun e => n (e ▸ h)
      exact (List.mem_erase_of_ne u).mpr (inc x (by simp [h])))
    have b := List.length_erase_of_mem m
    have p : ys.length≠0 := by cases ys <;> simp_all
    rw [List.length_cons]
    omega

theorem fills (h : Valid m w) (b : ∀ x, Inside m x → w x < m.height*m.width)
    (i : Nat) (a : i<m.height*m.width) : ∃ x, Inside m x ∧ w x=i := by
  have d : ((cells m).map w).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (once m)
    intro x y r s t e
    exact t (h.unique _ _ (on_sheet.mp r) (on_sheet.mp s) e)
  suffices g : i ∈ (cells m).map w by
    obtain ⟨x,k,z⟩ := List.mem_map.mp g
    exact ⟨x,on_sheet.mp k,z⟩
  apply Classical.byContradiction
  intro missing
  have f := capacity (ys:=List.range (m.height*m.width)) (List.nodup_cons.mpr ⟨missing,d⟩) (by
    intro z e
    apply List.mem_range.mpr
    rcases List.mem_cons.mp e with rfl|g
    · exact a
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp g
    exact b _ (on_sheet.mp k))
  simp only [List.length_cons,List.length_map,List.length_range,length] at f
  omega

end Compression

theorem Valid.compress {m : Sheet} {w : Layers} (h : Valid m w) :
    PermutationStack m (Compression.rank m w) :=
  ⟨Compression.preserve h, fun _ i => Compression.bound i w,
   Compression.fills (Compression.preserve h) (fun _ i => Compression.bound i w)⟩

theorem permutation_iff (m : Sheet) : Foldable m ↔ ∃ w, PermutationStack m w := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,h.compress⟩
  rintro ⟨w,h⟩
  exact ⟨w,h.toValid⟩

#print axioms permutation_iff
end ThreeRows.Rectangles
