import RAMExecution

/-! A concrete implementation of the geometric checker on an ordered
list of free cells. It needs one sequential deletion pass per piece.
No set conversion or sort is performed by this implementation. -/

namespace PalletLoading.Waste.RAM.Queue
open Word Lines Finset

def earlier (p q : Cell) : Prop := p.2<q.2 ∨ (p.2=q.2 ∧ p.1<q.1)

def row (W y : ℕ) := (List.range W).map (fun x => (x,y))

def sheet (W H : ℕ) := (List.range H).flatMap (row W)

variable {u : List Cell} {z : Cell} {W H : ℕ}

theorem row_mem {y : ℕ} : z∈row W y ↔ z.1<W ∧ z.2=y := by
  obtain ⟨i,j⟩ := z
  simp [row,Prod.ext_iff,eq_comm]

theorem sheet_set (W H : ℕ) : (sheet W H).toFinset=range W ×ˢ range H := by
  ext z
  simp only [sheet,List.mem_toFinset,List.mem_flatMap,row_mem,mem_product,
    List.mem_range,mem_range]
  constructor
  · rintro ⟨y,hy,l,r⟩
    exact ⟨l,r.symm ▸ hy⟩
  · rintro ⟨l,r⟩
    exact ⟨_,r,l,rfl⟩

private theorem row_sorted (W y : ℕ) : (row W y).Pairwise earlier := by
  rw [row,List.pairwise_map]
  apply List.pairwise_lt_range.imp
  exact fun {_ _} h => Or.inr ⟨rfl,h⟩

private theorem sorted (W : ℕ) (l : List ℕ) (h : l.Pairwise (·<·)) :
    (l.flatMap (row W)).Pairwise earlier := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨lt,p⟩ := List.pairwise_cons.mp h
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨row_sorted _ _,ih p,?_⟩
    intro x hx y hy
    obtain ⟨j,mem,e⟩ := List.mem_flatMap.mp hy
    exact Or.inl (by rw [(row_mem.mp hx).2,(row_mem.mp e).2]; exact lt _ mem)

theorem sheet_sorted (W H : ℕ) : (sheet W H).Pairwise earlier :=
  sorted W _ List.pairwise_lt_range

theorem count (h : u.Pairwise earlier) : u.toFinset.card=u.length := by
  refine List.toFinset_card_of_nodup (h.imp ?_)
  intro x y e eq
  unfold earlier at e
  subst y
  omega

theorem first_unique (h : (z::u).Pairwise earlier) (p : (z::u).toFinset.Nonempty) :
    Quick.next (z::u).toFinset p=z := by
  rw [Quick.next_eq]
  let S := (z::u).toFinset
  let f := first S p
  have hit : z∈S := List.mem_toFinset.mpr List.mem_cons_self
  have good : f∈z::u := List.mem_toFinset.mp (first_mem p)
  rcases List.mem_cons.mp good with r|r
  · exact r
  have cmp := (List.pairwise_cons.mp h).1 _ r
  have low : f.2≤z.2 := min'_le _ _
    (show z.2∈S.image Prod.snd from mem_image.mpr ⟨_,hit,rfl⟩)
  have eq : z.2=f.2 := by unfold earlier at cmp; omega
  have left : z.1∈(S.filter fun q => q.2=f.2).image Prod.fst :=
    mem_image.mpr ⟨_,mem_filter.mpr ⟨hit,eq⟩,rfl⟩
  have lx : f.1≤z.1 := min'_le _ _ left
  unfold earlier at cmp
  omega

def keep (p : Box) (z : Cell) : Bool :=
  decide (¬ ((p.x≤z.1 ∧ z.1<p.x+p.w) ∧ (p.y≤z.2 ∧ z.2<p.y+p.h)))

theorem remove_eq (p : Box) (u : List Cell) :
    (u.filter (keep p)).toFinset=Quick.remove u.toFinset p := by
  ext z
  simp only [Quick.remove,mem_filter,List.mem_toFinset,List.mem_filter,keep,decide_eq_true_eq]

theorem remove_sorted (p : Box) (h : u.Pairwise earlier) :
    (u.filter (keep p)).Pairwise earlier := h.filter _

#print axioms sheet_set
#print axioms sheet_sorted
#print axioms first_unique
#print axioms remove_eq
end PalletLoading.Waste.RAM.Queue
