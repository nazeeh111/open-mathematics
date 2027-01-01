import CellTapes

/-!
The transform of the whole interior gives exactly the selected
footprints. A bottom contact gains a uniform correction for the
whole horizontal interval it owns. A top contact needs no correction.
-/
namespace PalletLoading.Cells.Section
noncomputable section

structure Inner where
  originX : ℕ
  originY : ℕ
  kind : Bool

def Inner.foot (e : Inner) : Piece := ⟨e.kind,e.originX,false⟩
def Inner.up (e : Inner) : Piece := ⟨!e.kind,e.originY,false⟩

def FitsInside (a b W H : ℕ) (s : List Inner) : Prop :=
  ∀ e ∈ s, e.originX + width a b e.kind ≤ W ∧ e.originY + other a b e.kind ≤ H

def occupied (a b x : ℕ) (s : List Inner) (j : ℕ) : ℤ :=
  total s (fun e => strip a b e.foot x * strip a b e.up j)

def visible (a b y : ℕ) (s : List Inner) : List Piece :=
  selected s (fun e => hit (width a b e.kind) y e.originY == 1) Inner.foot

variable {a b W H x y : ℕ} {s : List Inner} {e : Tape}

theorem visible_fit (h : FitsInside a b W H s) (y : ℕ) :
    Fitted a b W (visible a b y s) :=
  selected_fit (fun t ht => (h t ht).1)

theorem slide_inside (cop : a.Coprime b) (sm : y < a*b) (h : FitsInside a b W H s)
    (x : ℕ) :
    slide a b H y (occupied a b x s) = raster a b (visible a b y s) x := by
  unfold occupied visible
  rw [slide_total,selected_sum]
  apply total_eq
  intro z hz
  have dual : width a b z.up.kind = other a b z.kind := by
    cases t : z.kind <;> simp [Inner.up,width,other,t]
  have fit : z.up.start + width a b z.up.kind ≤ H := by
    rw [dual]
    exact (h z hz).2
  have key : other a b z.up.kind = width a b z.kind := by
    cases t : z.kind <;> simp [Inner.up,width,other,t]
  rw [slide_times,slide_strip_hit cop sm _ fit,aligned,key]
  change _ * hit (width a b z.kind) y z.originY = _
  rcases hit_bit (width a b z.kind) y z.originY with off|on
  · simp [off]
  · simp [on]

def horizon (a b H x : ℕ) (top : Bool) (e : Tape) (j : ℕ) : ℤ :=
  total e.contacts (fun f => strip a b f.face x * edge H f.depth top j)

def blankCost (a b y : ℕ) (top : Bool) : ℤ := if top then 0 else 1 - reach a b y 0

def extraBit (a b H y : ℕ) (top : Bool) (f : Contact) : Bool :=
  if top then reach a b y (H-f.depth) == 1 else reach a b y f.depth == 0

def marked (f : Contact) : Piece := { f.face with extra := true }

def dummies (a b H y : ℕ) (top : Bool) (e : Tape) : List Piece :=
  selected e.contacts (extraBit a b H y top) marked

theorem dummies_fit (h : Proper a b W H e) (y : ℕ) (top : Bool) :
    Fitted a b W (dummies a b H y top e) :=
  selected_fit (fun _ hf => h.fit hf)

theorem dummy_piece (a b : ℕ) (inside : y < H) {f : Contact} (small : f.depth ≤ H)
    (top : Bool) (x : ℕ) :
    slide a b H y (fun i => strip a b f.face x * edge H f.depth top i) +
      blankCost a b y top * strip a b f.face x =
    if extraBit a b H y top f then strip a b (marked f) x else 0 := by
  have same : strip a b (marked f) x = strip a b f.face x := rfl
  rw [slide_times,same]
  cases top with
  | false =>
    rw [slide_near a b y small]
    rcases reach_bit a b y f.depth with e|e <;> simp [blankCost,extraBit,e] <;> ring
  | true =>
    rw [slide_far a b inside small]
    rcases reach_bit a b y (H-f.depth) with e|e <;> simp [blankCost,extraBit,e]

theorem slide_horizon (h : Proper a b W H e) (inside : y < H) (x : ℕ) (top : Bool) :
    slide a b H y (horizon a b H x top e) +
      blankCost a b y top * total e.contacts (fun f => strip a b f.face x) =
    raster a b (dummies a b H y top e) x := by
  unfold horizon dummies
  rw [slide_total,total_split,selected_sum]
  exact total_eq (fun f hf => dummy_piece a b inside (h.depth f hf) top x)

end
end PalletLoading.Cells.Section
