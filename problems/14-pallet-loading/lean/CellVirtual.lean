import CellDummies
import CellBorders

/-!
An exact, integral covering includes whole tiles, four corner
rectangles and four ordered contact lists. Transforming one column
at a time yields an actual interval partition for each nonblank
virtual row. This does not assume the virtual partition in advance.
-/
namespace PalletLoading.Cells.Section

open Finset
noncomputable section

structure Frame where
  inside : List Inner
  west : Tape
  east : Tape
  south : Tape
  north : Tape

/-- Vertical panels include the corner pieces. Horizontal runs omit them. -/
def load (a b W H : ℕ) (F : Frame) (i j : ℕ) : ℤ :=
  occupied a b i F.inside j +
  sidePanel a b W H i false F.west j +
  sidePanel a b W H i true F.east j +
  horizon a b H i false F.south j +
  horizon a b H i true F.north j

def mirror (c : Corner) : Corner := ⟨c.depth,c.extent⟩

structure Tiling (a b W H : ℕ) (F : Frame) : Prop where
  inside : FitsInside a b W H F.inside
  west : Proper a b H W F.west
  east : Proper a b H W F.east
  south : Proper a b W H F.south
  north : Proper a b W H F.north
  sw : F.south.low = mirror F.west.low
  se : F.south.high = mirror F.east.low
  nw : F.north.low = mirror F.west.high
  ne : F.north.high = mirror F.east.high
  cover : ∀ i < W, ∀ j < H, load a b W H F i j = 1

def items (a b H y : ℕ) (F : Frame) :=
  visible a b y F.inside ++ dummies a b H y false F.south ++ dummies a b H y true F.north

def Blank (a b y : ℕ) (F : Frame) : Prop :=
  F.south.wall = true ∧ reach a b y 0 = 0

variable {a b W H x y : ℕ} {F : Frame}

theorem Tiling.items_fit (h : Tiling a b W H F) (y : ℕ) :
    Fitted a b W (items a b H y F) := by
  intro e he
  simp only [items,List.mem_append] at he
  rcases he with (h1|h2)|h3
  · exact visible_fit h.inside y e h1
  · exact dummies_fit h.south y false e h2
  · exact dummies_fit h.north y true e h3

theorem Tiling.loaded (h : Tiling a b W H F) (hx : x < W) (hy : y < H) :
    slide a b H y (load a b W H F x) = reach a b y 0 := by
  have equal : slide a b H y (load a b W H F x) = slide a b H y (tailStep 0) := by
    unfold slide
    apply sum_congr rfl
    intro j hj
    rw [h.cover x hx j (mem_range.mp hj)]
    simp [tailStep]
  rw [equal,slide_step a b y (Nat.zero_le H),reach_zero a b hy,sub_zero]

theorem Tiling.base_row (h : Tiling a b W H F) (hx : x < W) :
    edge W F.west.low.depth false x + edge W F.east.low.depth true x +
      total F.south.contacts (fun e => strip a b e.face x) =
        if F.south.wall then 0 else 1 := by
  have l : F.south.low.extent = F.west.low.depth := by rw [h.sw]; rfl
  have r : F.south.high.extent = F.east.low.depth := by rw [h.se]; rfl
  rw [←l,←r]
  cases hw : F.south.wall with
  | false => exact h.south.base hw hx
  | true =>
    obtain ⟨lo,hi,nil⟩ := h.south.empty hw
    simp [lo,hi,nil,edge_empty]

theorem Tiling.balance (h : Tiling a b W H F) (cop : a.Coprime b) (size : H < a*b)
    (hx : x < W) (hy : y < H) :
    raster a b (items a b H y F) x +
      edge W (border a b y F.west) false x + edge W (border a b y F.east) true x =
      if F.south.wall then reach a b y 0 else 1 := by
  have sm := hy.trans size
  have overall := h.loaded hx hy
  unfold load at overall
  simp only [slide_add] at overall
  unfold items
  rw [raster_add,raster_add,
      ←slide_inside cop sm h.inside,
      ←slide_horizon h.south hy,
      ←slide_horizon h.north hy,
      ←slide_panel h.west cop sm hy,
      ←slide_panel h.east cop sm hy]
  calc
    _ = (slide a b H y (occupied a b x F.inside) +
          slide a b H y (sidePanel a b W H x false F.west) +
          slide a b H y (sidePanel a b W H x true F.east) +
          slide a b H y (horizon a b H x false F.south) +
          slide a b H y (horizon a b H x true F.north)) +
        (1-reach a b y 0) *
          (edge W F.west.low.depth false x + edge W F.east.low.depth true x +
          total F.south.contacts (fun e => strip a b e.face x)) := by
        simp only [blankCost,Bool.false_eq_true,if_false,if_true]
        ring
    _ = _ := by
      rw [overall,h.base_row hx]
      cases F.south.wall <;> simp

/-- The two endpoints are read just from the corresponding vertical
tapes and the row index. All selected pieces are used once, including
dummies whose physical positions can depend on the order. -/
theorem virtual_line (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (size : H < a*b) (h : Tiling a b W H F) (hy : y < H) (liveRow : ¬ Blank a b y F) :
    ∃ s, (items a b H y F).Perm s ∧
      Line a b (border a b y F.west) (W-border a b y F.east) s := by
  apply (partition_iff pa pb (h.items_fit y) (border_fits h.west y) (Nat.sub_le W _)).mp
  intro i hi
  have e := h.balance cop size hi hy
  rw [edge_near,edge_far (border_fits h.east y) i hi] at e
  have valid : (if F.south.wall then reach a b y 0 else 1) = 1 := by
    split
    · rcases reach_bit a b y 0 with hz|hz
      · exact False.elim (liveRow ⟨by assumption,hz⟩)
      · exact hz
    · rfl
  rw [valid] at e
  omega

theorem virtual_blank (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (size : H < a*b) (h : Tiling a b W H F) (hy : y < H) (empty : Blank a b y F) :
    items a b H y F = [] := by
  cases e : items a b H y F with
  | nil => rfl
  | cons u r =>
    have fit := h.items_fit y
    rw [e] at fit
    have stop := fit u List.mem_cons_self
    have pos := width_pos pa pb u.kind
    have hi : u.start < W := by omega
    have sum := h.balance cop size hi hy
    have rest := raster_nonneg a b u.start r
    rw [empty.1,if_pos rfl,empty.2,e,raster,inStrip,if_pos ⟨le_rfl,by omega⟩] at sum
    unfold edge inStrip at sum
    split_ifs at sum <;> omega

end
end PalletLoading.Cells.Section
