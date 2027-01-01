import CellMirror

/-!
A contact can be relevant to an addressed residue even if its
orientation lost the ordering comparison at that probe. The proofs
below require only its presence on the corresponding ordered side
and the two addressing congruences.
-/
namespace PalletLoading.Cells.Section
noncomputable section

variable {a b W H x y : ℕ} {F : Frame} {t : Inner} {f : Contact}

/-- A failed reachability test at a bottom contact supplies a
dummy in the virtual row. No selected ordinary tile has that start
residue and length. -/
theorem lower_pin (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F)
    (ht : t ∈ F.inside) (hf : f ∈ F.south.contacts)
    (kind : f.face.kind = t.kind)
    (key : f.face.start % other a b t.kind = t.originX % other a b t.kind)
    (hy : y < H) (res : t.originY % width a b t.kind = y % width a b t.kind)
    (absent : reach a b y f.depth = 0) : y < t.originY := by
  by_contra bad
  have ordinary : hit (width a b t.kind) y t.originY = 1 :=
    if_pos ⟨by omega,res⟩
  have whole : t.foot ∈ items a b H y F :=
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,beq_iff_eq.mpr ordinary⟩,rfl⟩))))
  have hole : marked f ∈ items a b H y F := by
    have keep : extraBit a b H y false f = true := by simp [extraBit,absent]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,keep⟩,rfl⟩))))
  have nonempty : ¬Blank a b y F := by
    intro empty
    rw [virtual_blank pa pb cop sy h hy empty] at whole
    simp at whole
  obtain ⟨_,perm,line⟩ := virtual_line pa pb cop sy h hy nonempty
  have extra : (marked f).matches a b t.originX := by
    simp only [Piece.matches,marked,kind,key]
  have inside : t.foot.matches a b t.originX := rfl
  have eq := line.unique cop ((Nat.sub_le _ _).trans_lt sx)
    (perm.mem_iff.mp hole) (perm.mem_iff.mp whole) kind extra inside
  have impossible : true = false := congrArg Piece.extra eq
  contradiction

theorem axes_sum (a b : ℕ) (k : Bool) : width a b k + other a b k = a+b := by
  cases k <;> simp [width,other,Nat.add_comm]

/-- A failed upper test forces the opposite threshold by reflection. -/
theorem upper_pin (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F)
    (ht : t ∈ F.inside) (hf : f ∈ F.north.contacts)
    (kind : f.face.kind = t.kind)
    (key : f.face.start % other a b t.kind = t.originX % other a b t.kind)
    (deep : y+a+b ≤ H) (res : t.originY % width a b t.kind = y % width a b t.kind)
    (absent : reach a b (H-a-b-y) f.depth = 0) : t.originY ≤ y := by
  have sum := axes_sum a b t.kind
  have eq := reflect_pin (width_pos pa pb t.kind) (h.inside t ht).2
    (show y + width a b t.kind + other a b t.kind ≤ H by omega) res
  rw [show H - other a b t.kind - t.originY =
      H-(t.originY+other a b t.kind) by omega,
      show H - width a b t.kind - other a b t.kind - y = H-a-b-y by omega] at eq
  have mem : flipInner a b H t ∈ (flipFrame a b H F).inside :=
    List.mem_map.mpr ⟨t,ht,rfl⟩
  exact eq.2.mp (lower_pin pa pb cop sx sy h.reflected mem hf kind key
    (by omega) eq.1 absent)

def turn (t : Inner) : Inner := ⟨t.originY,t.originX,!t.kind⟩

def transposeFrame (F : Frame) : Frame :=
  ⟨F.inside.map turn,F.south,F.north,F.west,F.east⟩

theorem turn_width (a b : ℕ) (k : Bool) : width a b (!k) = other a b k := by
  cases k <;> rfl

theorem turn_other (a b : ℕ) (k : Bool) : other a b (!k) = width a b k := by
  cases k <;> rfl

theorem turn_load (a b x y : ℕ) (s : List Inner) :
    occupied a b y (s.map turn) x = occupied a b x s y := by
  unfold occupied total
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  simp [strip,Inner.foot,Inner.up,turn,mul_comm]

theorem tape_turn (a b H x y : ℕ) (d : Bool) (e : Tape) :
    sideRun a b H x d e y = horizon a b H y d e x :=
  total_eq (fun _ _ => mul_comm _ _)

theorem mirror_twice (c : Corner) : mirror (mirror c) = c := rfl

theorem Tiling.transposed (h : Tiling a b W H F) :
    Tiling a b H W (transposeFrame F) where
  inside := by
    intro u hu
    change u ∈ F.inside.map turn at hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    simp only [turn,turn_width,turn_other]
    exact ⟨(h.inside t ht).2,(h.inside t ht).1⟩
  west := h.south
  east := h.north
  south := h.west
  north := h.east
  sw := by simp only [transposeFrame,h.sw,mirror_twice]
  se := by simp only [transposeFrame,h.nw,mirror_twice]
  nw := by simp only [transposeFrame,h.se,mirror_twice]
  ne := by simp only [transposeFrame,h.ne,mirror_twice]
  cover := by
    intro i hi j hj
    have orig := h.cover j hj i hi
    simp only [load,transposeFrame,sidePanel,turn_load,tape_turn,
      h.sw,h.se,h.nw,h.ne,mirror] at orig ⊢
    refine Eq.trans ?_ orig
    ring

theorem left_pin (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F)
    (ht : t ∈ F.inside) (hf : f ∈ F.west.contacts)
    (kind : f.face.kind = !t.kind)
    (key : f.face.start % width a b t.kind = t.originY % width a b t.kind)
    (hx : x < W) (res : t.originX % other a b t.kind = x % other a b t.kind)
    (absent : reach a b x f.depth = 0) : x < t.originX := by
  have mem : turn t ∈ (transposeFrame F).inside := List.mem_map.mpr ⟨t,ht,rfl⟩
  exact lower_pin pa pb cop sy sx h.transposed mem hf kind
    (by simpa only [turn,turn_other] using key) hx
    (by simpa only [turn,turn_width] using res) absent

theorem right_pin (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sx : W < a*b) (sy : H < a*b) (h : Tiling a b W H F)
    (ht : t ∈ F.inside) (hf : f ∈ F.east.contacts)
    (kind : f.face.kind = !t.kind)
    (key : f.face.start % width a b t.kind = t.originY % width a b t.kind)
    (deep : x+a+b ≤ W) (res : t.originX % other a b t.kind = x % other a b t.kind)
    (absent : reach a b (W-a-b-x) f.depth = 0) : t.originX ≤ x := by
  have mem : turn t ∈ (transposeFrame F).inside := List.mem_map.mpr ⟨t,ht,rfl⟩
  exact upper_pin pa pb cop sy sx h.transposed mem hf kind
    (by simpa only [turn,turn_other] using key) deep
    (by simpa only [turn,turn_width] using res) absent

end
end PalletLoading.Cells.Section
