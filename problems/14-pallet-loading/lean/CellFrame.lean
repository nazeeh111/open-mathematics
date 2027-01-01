import CellSlots

/-!
For a proposed ordered frame with fitting interior rectangles, the
southwest checks plus slot uniqueness are equivalent to exact physical
coverage. The forward direction derives uniqueness from actual rows.
-/
namespace PalletLoading.Cells.Section
noncomputable section

def origins (t : Bool) (s : List Inner) : List Origin :=
  (s.filter (fun e => e.kind == t)).map (fun e => (e.originX,e.originY))

def fixedArray (a b W H : ℕ) (F : Frame) : Board := fun i j =>
  sidePanel a b W H i false F.west j + sidePanel a b W H i true F.east j +
  horizon a b H i false F.south j + horizon a b H i true F.north j

variable {a b W H : ℕ} {s : List Inner} {F : Frame}

theorem origins_fit (fit : FitsInside a b W H s) (t : Bool) :
    Fits W H (width a b t) (other a b t) (origins t s) := by
  intro p hp
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hp
  obtain ⟨he,hk⟩ := List.mem_filter.mp mem
  rw [←beq_iff_eq.mp hk]
  exact fit e he

theorem origins_unique (h : List.Pairwise (fun i j => slotKey a b i ≠ slotKey a b j) s)
    (t : Bool) :
    uniqueSlots (other a b t) (width a b t) (origins t s) := by
  unfold uniqueSlots origins
  rw [List.pairwise_map]
  induction s with
  | nil => exact .nil
  | cons i s ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp h
    by_cases e : i.kind = t
    · rw [List.filter_cons,if_pos (beq_iff_eq.mpr e)]
      refine .cons ?_ (ih tail)
      intro j hj agree
      obtain ⟨mem,he⟩ := List.mem_filter.mp hj
      apply front j mem
      unfold addresses at agree
      simp only [slotKey,e,beq_iff_eq.mp he]
      exact Prod.ext rfl (Prod.ext agree.1.symm agree.2.symm)
    · rw [List.filter_cons,if_neg (fun he => e (beq_iff_eq.mp he))]
      exact ih tail

theorem occupied_eq (a b i j : ℕ) (s : List Inner) :
    occupied a b i s j =
      tiles b a (origins false s) i j + tiles a b (origins true s) i j := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    unfold occupied at ih ⊢
    unfold origins at ih ⊢
    rw [total_cons,ih]
    cases hk : z.kind <;> simp [strip,Inner.foot,Inner.up,hk,List.filter_cons,tiles,rect,width] <;> ring

theorem physical (a b W H : ℕ) (F : Frame) (i j : ℕ) :
    load a b W H F i j =
      tiles b a (origins false F.inside) i j + tiles a b (origins true F.inside) i j +
        fixedArray a b W H F i j := by
  rw [load,occupied_eq,fixedArray]
  ring

/-- The conditions on the outer data are explicit. No disjointness
or coverage hypothesis on a preselected tiling is used here. -/
theorem frame_iff (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sw : W < a*b) (sh : H < a*b) (fit : FitsInside a b W H F.inside)
    (west : Proper a b H W F.west) (east : Proper a b H W F.east)
    (south : Proper a b W H F.south) (north : Proper a b W H F.north)
    (ll : F.south.low = mirror F.west.low) (lr : F.south.high = mirror F.east.low)
    (ul : F.north.low = mirror F.west.high) (ur : F.north.high = mirror F.east.high) :
    Tiling a b W H F ↔
      uniqueSlots a b (origins false F.inside) ∧ uniqueSlots b a (origins true F.inside) ∧
      ∀ x < W, ∀ y < H,
        tileTest a b x y (origins false F.inside) + tileTest b a x y (origins true F.inside) =
          moment a b W H x y (fun i j => 1 - fixedArray a b W H F i j) := by
  have fa : Fits W H b a (origins false F.inside) := origins_fit fit false
  have fb : Fits W H a b (origins true F.inside) := origins_fit fit true
  constructor
  · intro h
    have distinct := no_repeated_slot pa pb cop sw sh h
    have ua : uniqueSlots a b (origins false F.inside) := origins_unique distinct false
    have ub : uniqueSlots b a (origins true F.inside) := origins_unique distinct true
    refine ⟨ua,ub,(exact_cover cop sw sh fa fb ua ub _).mp ?_⟩
    intro i hi j hj
    rw [←physical]
    exact h.cover i hi j hj
  · rintro ⟨ua,ub,tests⟩
    refine ⟨fit,west,east,south,north,ll,lr,ul,ur,?_⟩
    intro i hi j hj
    rw [physical]
    exact (exact_cover cop sw sh fa fb ua ub _).mpr tests i hi j hj

end
end PalletLoading.Cells.Section
