import CellContacts

/-!
The set of start keys of intervals on a virtual row depends only on
its two ends. A key specifies a length and the starting residue
modulo the other length. No bound is needed on the number of orders.
-/
namespace PalletLoading.Cells

variable {a b p q x : ℕ} {s t : List Piece}

theorem Line.same_number (cop : a.Coprime b) (bound : q < a*b)
    (l : Line a b p q s) (r : Line a b p q t) (k : Bool) :
    number k s = number k t := by
  have ep : q < width a b k * other a b k := by
    cases k
    · simpa [width, other, Nat.mul_comm] using bound
    · exact bound
  have cp : (width a b k).Coprime (other a b k) := by
    cases k
    · exact cop.symm
    · exact cop
  exact (unique_repr cp ep (l.extent k) (r.extent k)).1

theorem Line.same_keys (cop : a.Coprime b) (bound : q < a*b)
    (l : Line a b p q s) (r : Line a b p q t) (k : Bool) (x : ℕ) :
    Occurs a b x k s ↔ Occurs a b x k t := by
  rw [l.starts,r.starts,l.same_number cop bound r k]

namespace Section

variable {W H y : ℕ} {F G : Frame} {z : Inner}

structure SameOrder (F G : Frame) : Prop where
  west : F.west = G.west
  east : F.east = G.east
  south : F.south = G.south
  north : F.north = G.north

theorem SameOrder.symm (h : SameOrder F G) : SameOrder G F :=
  ⟨h.west.symm,h.east.symm,h.south.symm,h.north.symm⟩

theorem SameOrder.transpose (h : SameOrder F G) :
    SameOrder (transposeFrame F) (transposeFrame G) :=
  ⟨h.south,h.north,h.west,h.east⟩

def matchKey (a b : ℕ) (z u : Inner) :=
  slotKey a b z = slotKey a b u

/-- A tile in the first filling has one of the same slot at or below
its bottom in the second filling. The proof selects the virtual row
through the lower side of the first tile. -/
theorem bottom_le (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F)
    (g : Tiling a b W H G) (same : SameOrder F G) (hz : z ∈ F.inside) :
    ∃ u ∈ G.inside, matchKey a b z u ∧ u.originY ≤ z.originY := by
  let y := z.originY
  have pos : 0 < other a b z.kind := by cases z.kind; exact pa; exact pb
  have hy : y < H := lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (h.inside z hz).2
  have active : hit (width a b z.kind) y z.originY = 1 := if_pos ⟨le_rfl,rfl⟩
  have vp : z.foot ∈ visible a b y F.inside :=
    List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,beq_iff_eq.mpr active⟩,rfl⟩
  have hp : z.foot ∈ items a b H y F :=
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inl vp)))
  have nb : ¬Blank a b y F := by
    intro bad
    rw [virtual_blank pa pb cop sy h hy bad] at hp
    simp at hp
  have otherNb : ¬Blank a b y G := by simpa only [Blank,same.south] using nb
  obtain ⟨s,sp,sl⟩ := virtual_line pa pb cop sy h hy nb
  obtain ⟨t,tp,tl⟩ := virtual_line pa pb cop sy g hy otherNb
  rw [←same.west,←same.east] at tl
  have bound := (Nat.sub_le W (border a b y F.east)).trans_lt sx
  have occ : Occurs a b z.originX z.kind s := ⟨z.foot,sp.mem_iff.mp hp,rfl,rfl⟩
  obtain ⟨e,he,hk,hr⟩ := (sl.same_keys cop bound tl z.kind z.originX).mp occ
  have noDummy (mem : e ∈ items a b H y F) (ex : e.extra = true) : False := by
    have eq : e = z.foot :=
      sl.unique cop bound (sp.mem_iff.mp mem) (sp.mem_iff.mp hp) hk hr rfl
    rw [eq] at ex
    exact Bool.false_ne_true ex
  have vis : e ∈ visible a b y G.inside := by
    have prev := tp.mem_iff.mpr he
    simp only [items,List.mem_append] at prev
    rcases prev with (v|l)|r
    · exact v
    · rw [←same.south] at l
      have extra : e.extra = true := by
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp l
        rfl
      exact False.elim (noDummy (List.mem_append.mpr (.inl
        (List.mem_append.mpr (.inr l)))) extra)
    · rw [←same.north] at r
      have extra : e.extra = true := by
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp r
        rfl
      exact False.elim (noDummy (List.mem_append.mpr (.inr r)) extra)
  obtain ⟨u,hmem,rfl⟩ := List.mem_map.mp vis
  obtain ⟨hu,aligned⟩ := List.mem_filter.mp hmem
  have hitU : hit (width a b u.kind) y u.originY = 1 := beq_iff_eq.mp aligned
  unfold hit at hitU
  split at hitU
  · rename_i reachU
    refine ⟨u,hu,?_,reachU.1⟩
    change u.kind = z.kind at hk
    change u.originX % other a b u.kind = z.originX % other a b u.kind at hr
    unfold matchKey slotKey
    rw [←hk]
    exact Prod.ext rfl (Prod.ext hr.symm reachU.2.symm)
  · contradiction

end Section
end PalletLoading.Cells
