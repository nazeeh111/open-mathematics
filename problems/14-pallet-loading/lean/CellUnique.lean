import CellOrders

/-!
For a fixed order on all four tapes, the coordinates of the entire
interior tiling are forced. Each direction uses the virtual row
partition through a tile and the uniqueness of a repeated slot.
-/
namespace PalletLoading.Cells.Section

variable {a b W H : ℕ} {F G : Frame} {z u : Inner}

theorem single_value {s : List Inner}
    (distinct : s.Pairwise (fun p q => slotKey a b p ≠ slotKey a b q))
    (hz : z ∈ s) (hu : u ∈ s) (eq : slotKey a b z = slotKey a b u) : z = u := by
  induction s with
  | nil => simp at hz
  | cons p t ih =>
    obtain ⟨diff,tail⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp hz with h|h
    · subst z
      rcases List.mem_cons.mp hu with r|r
      · exact r.symm
      · exact False.elim (diff u r eq)
    · rcases List.mem_cons.mp hu with r|r
      · subst u
        exact False.elim (diff z h eq.symm)
      · exact ih tail h r

theorem bottom_equal (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F)
    (g : Tiling a b W H G) (same : SameOrder F G) (hz : z ∈ F.inside)
    (hu : u ∈ G.inside) (key : matchKey a b z u) : z.originY = u.originY := by
  obtain ⟨z',hz',zk,low⟩ := bottom_le pa pb cop sx sy g h same.symm hu
  obtain ⟨u',hu',uk,high⟩ := bottom_le pa pb cop sx sy h g same hz
  have early := single_value (no_repeated_slot pa pb cop sx sy h) hz hz'
    (Eq.trans key zk)
  have late := single_value (no_repeated_slot pa pb cop sx sy g) hu hu'
    (Eq.trans (Eq.symm key) uk)
  subst z'
  subst u'
  omega

theorem matchKey.turn_same (key : matchKey a b z u) :
    matchKey a b (turn z) (turn u) := by
  obtain ⟨kind,parts⟩ := Prod.mk.inj key
  simp only [matchKey,slotKey,turn,turn_width,turn_other]
  exact Prod.ext (congrArg Bool.not kind) (Prod.ext (Prod.mk.inj parts).2 (Prod.mk.inj parts).1)

theorem same_origin (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F)
    (g : Tiling a b W H G) (same : SameOrder F G) (hz : z ∈ F.inside)
    (hu : u ∈ G.inside) (key : matchKey a b z u) : z = u := by
  have eqY := bottom_equal pa pb cop sx sy h g same hz hu key
  have first : turn z ∈ (transposeFrame F).inside := List.mem_map.mpr ⟨z,hz,rfl⟩
  have last : turn u ∈ (transposeFrame G).inside := List.mem_map.mpr ⟨u,hu,rfl⟩
  have eqX : z.originX = u.originX := bottom_equal pa pb cop sy sx h.transposed
    g.transposed same.transpose first last key.turn_same
  have kind := (Prod.mk.inj key).1
  cases z
  cases u
  rw [Inner.mk.injEq]
  exact ⟨eqX,eqY,kind⟩

/-- The two ordered windows have exactly the same interior rectangles,
with no duplicated slots in either list. No agreement of the interior
lists or of their lengths is assumed. -/
theorem Tiling.order_unique (h : Tiling a b W H F) (g : Tiling a b W H G)
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (same : SameOrder F G) (z : Inner) :
    z ∈ F.inside ↔ z ∈ G.inside := by
  constructor
  · intro hz
    obtain ⟨u,hu,key,_⟩ := bottom_le pa pb cop sx sy h g same hz
    rw [same_origin pa pb cop sx sy h g same hz hu key]
    exact hu
  · intro hz
    obtain ⟨u,hu,key,_⟩ := bottom_le pa pb cop sx sy g h same.symm hz
    rw [same_origin pa pb cop sx sy g h same.symm hz hu key]
    exact hu

end PalletLoading.Cells.Section
