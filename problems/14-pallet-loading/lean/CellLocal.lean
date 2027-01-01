import CellPaired
import CellCounterparts

/-!
For possibly different orders, equality of the two end exclusions
at a single probe suffices to transport an addressed threshold. Dummies
can move, so we transfer their keys rather than their geometric starts.
-/
namespace PalletLoading.Cells.Section

variable {a b W H y : ℕ} {F G : Frame} {z u : Inner}

/-- The two probes have the same pair of exclusions. -/
def SameEnds (a b y : ℕ) (F G : Frame) : Prop :=
  border a b y F.west = border a b y G.west ∧
  border a b y F.east = border a b y G.east

theorem SameEnds.symm (h : SameEnds a b y F G) : SameEnds a b y G F :=
  ⟨h.1.symm,h.2.symm⟩

theorem carried_start (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F)
    (g : Tiling a b W H G) (same : SameBoundary F G) (ends : SameEnds a b y F G)
    (hy : y < H) (hz : z ∈ F.inside) (res : z.originY % width a b z.kind = y % width a b z.kind)
    (active : z.originY ≤ y) :
    ∃ v ∈ G.inside, slotKey a b v = slotKey a b z ∧ v.originY ≤ y := by
  have sel : hit (width a b z.kind) y z.originY = 1 := if_pos ⟨active,res⟩
  have vp : z.foot ∈ visible a b y F.inside :=
    List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,beq_iff_eq.mpr sel⟩,rfl⟩
  have hp : z.foot ∈ items a b H y F :=
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inl vp)))
  have nb : ¬Blank a b y F := by
    intro bad
    rw [virtual_blank pa pb cop sy h hy bad] at hp
    simp at hp
  have otherNb : ¬Blank a b y G := by simpa only [Blank,same.south.wall] using nb
  obtain ⟨s,sp,sl⟩ := virtual_line pa pb cop sy h hy nb
  obtain ⟨t,tp,tl⟩ := virtual_line pa pb cop sy g hy otherNb
  rw [←ends.1,←ends.2] at tl
  have bound := (Nat.sub_le W (border a b y F.east)).trans_lt sx
  have occ : Occurs a b z.originX z.kind s := ⟨z.foot,sp.mem_iff.mp hp,rfl,rfl⟩
  obtain ⟨e,he,hk,hr⟩ := (sl.same_keys cop bound tl z.kind z.originX).mp occ
  have noDummy (j : Piece) (mem : j ∈ items a b H y F)
      (ex : j.extra = true) (key : pieceKey a b e = pieceKey a b j) : False := by
    have kind := (Prod.mk.inj key).1
    have hitKey := (Prod.mk.inj key).2
    have useRes : j.matches a b z.originX := by
      unfold Piece.matches
      rw [←hitKey,←kind]
      exact hr
    have eq : j = z.foot :=
      sl.unique cop bound (sp.mem_iff.mp mem) (sp.mem_iff.mp hp) (kind.symm.trans hk) useRes rfl
    rw [eq] at ex
    exact Bool.false_ne_true ex
  have vis : e ∈ visible a b y G.inside := by
    have prev := tp.mem_iff.mpr he
    simp only [items,List.mem_append] at prev
    rcases prev with (v|l)|r
    · exact v
    · obtain ⟨j,mem,key⟩ := dummy_keys g.south h.south same.south.symm _ _ l
      have extra : j.extra = true := by
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        rfl
      exact False.elim (noDummy j (List.mem_append.mpr (.inl
        (List.mem_append.mpr (.inr mem)))) extra key)
    · obtain ⟨j,mem,key⟩ := dummy_keys g.north h.north same.north.symm _ _ r
      have extra : j.extra = true := by
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        rfl
      exact False.elim (noDummy j (List.mem_append.mpr (.inr mem)) extra key)
  obtain ⟨v,hmem,rfl⟩ := List.mem_map.mp vis
  obtain ⟨hv,aligned⟩ := List.mem_filter.mp hmem
  have hitV : hit (width a b v.kind) y v.originY = 1 := beq_iff_eq.mp aligned
  unfold hit at hitV
  split at hitV
  · rename_i reachV
    refine ⟨v,hv,?_,reachV.1⟩
    change v.kind = z.kind at hk
    change v.originX % other a b v.kind = z.originX % other a b v.kind at hr
    unfold slotKey
    rw [hk] at hr reachV ⊢
    exact Prod.ext rfl (Prod.ext hr (reachV.2.trans res.symm))
  · contradiction

theorem threshold_local (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F)
    (g : Tiling a b W H G) (same : SameBoundary F G) (ends : SameEnds a b y F G)
    (hy : y < H) (hz : z ∈ F.inside) (hu : u ∈ G.inside) (key : slotKey a b z = slotKey a b u)
    (res : z.originY % width a b z.kind = y % width a b z.kind) :
    z.originY ≤ y ↔ u.originY ≤ y := by
  constructor
  · intro le
    obtain ⟨v,hv,eq,active⟩ := carried_start pa pb cop sx sy h g same ends hy hz res le
    rw [single_value (no_repeated_slot pa pb cop sx sy g) hu hv (key.symm.trans eq.symm)]
    exact active
  · intro le
    have kind := (Prod.mk.inj key).1
    have ry : u.originY % width a b u.kind = y % width a b u.kind := by
      rw [←(Prod.mk.inj (Prod.mk.inj key).2).2,←kind]
      exact res
    obtain ⟨v,hv,eq,active⟩ := carried_start pa pb cop sx sy g h same.symm ends.symm hy hu ry le
    rw [single_value (no_repeated_slot pa pb cop sx sy h) hz hv (key.trans eq.symm)]
    exact active

end PalletLoading.Cells.Section
