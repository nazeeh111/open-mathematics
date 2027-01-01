import CellFrame

/-!
Reflection of an ordered window. These lemmas keep zero-depth pieces,
reverse the order on each vertical tape and exchange the horizontal
tapes. They let a dummy at the far end force an ordinary start.
-/
namespace PalletLoading.Cells
namespace Section
noncomputable section

def flipPiece (a b H : ℕ) (e : Piece) : Piece :=
  { e with start := H-(e.start+width a b e.kind) }

def flipContact (a b H : ℕ) (e : Contact) : Contact :=
  { e with face := flipPiece a b H e.face }

def flipTape (a b H : ℕ) (e : Tape) : Tape :=
  ⟨e.high,e.low,(e.contacts.map (flipContact a b H)).reverse,e.wall⟩

def flipInner (a b H : ℕ) (t : Inner) : Inner :=
  { t with originY := H-(t.originY + other a b t.kind) }

def flipFrame (a b H : ℕ) (F : Frame) : Frame :=
  ⟨F.inside.map (flipInner a b H),flipTape a b H F.west,
    flipTape a b H F.east,F.north,F.south⟩

variable {a b W H x y p q d : ℕ} {e : Tape} {s : List Piece} {F : Frame}

theorem snoc (h : Line a b p q s) (f : Piece) (e : q = f.start) :
    Line a b p (f.start + width a b f.kind) (s++[f]) := by
  induction h with
  | nil => rw [e]; exact .cons f (.nil _)
  | cons u tail ih => exact .cons u (ih e)

theorem line_flipped (h : Line a b p q s) (fit : q ≤ H) :
    Line a b (H-q) (H-p) (s.map (flipPiece a b H)).reverse := by
  induction h with
  | nil => exact .nil _
  | cons t tail ih =>
    have step := snoc (ih fit) (flipPiece a b H t) rfl
    have le := tail.le.trans fit
    have e : (flipPiece a b H t).start + width a b (flipPiece a b H t).kind =
        H-t.start := by simp only [flipPiece]; omega
    rw [e] at step
    rw [List.map_cons,List.reverse_cons]
    exact step

theorem flip_proper (h : Proper a b H W e) :
    Proper a b H W (flipTape a b H e) where
  low := h.high
  high := h.low
  front := h.back
  back := h.front
  depth := by
    intro u hu
    change u ∈ (e.contacts.map (flipContact a b H)).reverse at hu
    rw [List.mem_reverse] at hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact h.depth v hv
  fills := by
    intro active
    have g := line_flipped (h.fills active) (Nat.sub_le H e.high.extent)
    rw [show H-(H-e.high.extent) = e.high.extent by have := h.high; omega] at g
    simpa only [flipTape,List.map_reverse,List.map_map,Function.comp_def,flipContact] using g
  empty := by
    intro inactive
    obtain ⟨l,r,q⟩ := h.empty inactive
    simp [flipTape,l,r,q]

theorem reflect_interval (fit : p+d ≤ H) (hy : y < H) :
    inStrip (H-(p+d)) d y = inStrip p d (H-1-y) := by
  unfold inStrip
  split_ifs <;> omega

theorem reflect_edge (fit : d ≤ H) (hy : y < H) (far : Bool) :
    edge H d far y = edge H d (!far) (H-1-y) := by
  cases far <;> simp [edge,inStrip] <;> split_ifs <;> omega

theorem reflect_occupied (h : FitsInside a b W H F.inside) (hy : y < H) (x : ℕ) :
    occupied a b x (flipFrame a b H F).inside y = occupied a b x F.inside (H-1-y) := by
  unfold occupied
  change total (F.inside.map (flipInner a b H)) _ = _
  unfold total
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have fit := (h t ht).2
  have e : width a b t.up.kind = other a b t.kind := by
    cases hk : t.kind <;> simp [Inner.up,width,other,hk]
  change strip a b t.foot x *
    inStrip (H-(t.originY+other a b t.kind)) (width a b t.up.kind) y =
    strip a b t.foot x * inStrip t.originY (width a b t.up.kind) (H-1-y)
  rw [e,reflect_interval fit hy]

theorem reflect_horizon (h : Proper a b W H e) (hy : y < H) (x : ℕ) (far : Bool) :
    horizon a b H x far e y = horizon a b H x (!far) e (H-1-y) := by
  apply total_eq
  intro t ht
  rw [reflect_edge (h.depth t ht) hy far]

theorem reflect_run (h : Proper a b H W e) (hy : y < H) (x : ℕ) (far : Bool) :
    sideRun a b W x far (flipTape a b H e) y = sideRun a b W x far e (H-1-y) := by
  unfold sideRun
  simp only [total,flipTape,List.map_reverse,List.sum_reverse,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  change edge W t.depth far x *
    inStrip (H-(t.face.start+width a b t.face.kind)) (width a b t.face.kind) y =
    edge W t.depth far x * inStrip t.face.start (width a b t.face.kind) (H-1-y)
  rw [reflect_interval (h.fit ht) hy]

theorem reflect_panel (h : Proper a b H W e) (hy : y < H) (x : ℕ) (far : Bool) :
    sidePanel a b W H x far (flipTape a b H e) y =
      sidePanel a b W H x far e (H-1-y) := by
  unfold sidePanel
  rw [reflect_run h hy]
  change _ + edge W e.high.depth far x * edge H e.high.extent false y +
    edge W e.low.depth far x * edge H e.low.extent true y = _
  rw [reflect_edge h.high hy false,reflect_edge h.low hy true]
  simp only [Bool.not_true,Bool.not_false]
  ring

theorem Tiling.reflected (h : Tiling a b W H F) :
    Tiling a b W H (flipFrame a b H F) where
  inside := by
    intro t ht
    change t ∈ F.inside.map (flipInner a b H) at ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨l,r⟩ := h.inside v hv
    exact ⟨l,by simp only [flipInner]; omega⟩
  west := flip_proper h.west
  east := flip_proper h.east
  south := h.north
  north := h.south
  sw := h.nw
  se := h.ne
  nw := h.sw
  ne := h.se
  cover := by
    intro x hx y hy
    unfold load
    rw [reflect_occupied h.inside hy]
    change _ + sidePanel a b W H x false (flipTape a b H F.west) y +
      sidePanel a b W H x true (flipTape a b H F.east) y +
      horizon a b H x false F.north y + horizon a b H x true F.south y = 1
    rw [reflect_panel h.west hy,reflect_panel h.east hy,reflect_horizon h.north hy x false,
      reflect_horizon h.south hy x true]
    simp only [Bool.not_true,Bool.not_false]
    have val := h.cover x hx (H-1-y) (by omega)
    unfold load at val
    omega

end
end Section
end PalletLoading.Cells
