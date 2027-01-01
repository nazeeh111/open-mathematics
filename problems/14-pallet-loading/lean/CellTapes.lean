import CellPartition

/-!
A contact consists of a length-a or length-b interval on a side
and a separate penetration depth. The two end portions record an
extent along this side and a depth measured inward. Zero extents
are allowed at corners.
-/
namespace PalletLoading.Cells
namespace Section

open Finset
noncomputable section

structure Contact where
  face : Piece
  depth : ℕ

structure Corner where
  extent : ℕ
  depth : ℕ

structure Tape where
  low : Corner
  high : Corner
  contacts : List Contact
  wall : Bool

/-- W is the span along the tape. H bounds perpendicular depths. -/
structure Proper (a b W H : ℕ) (e : Tape) : Prop where
  low : e.low.extent ≤ W
  high : e.high.extent ≤ W
  front : e.low.depth ≤ H
  back : e.high.depth ≤ H
  depth : ∀ f ∈ e.contacts, f.depth ≤ H
  fills : e.wall = false →
    Line a b e.low.extent (W-e.high.extent) (e.contacts.map Contact.face)
  empty : e.wall = true →
    e.low = ⟨0,0⟩ ∧ e.high = ⟨0,0⟩ ∧ e.contacts = []

def total {α : Type*} (s : List α) (g : α → ℤ) := (s.map g).sum

variable {α : Type*} {a b N W H x y d p : ℕ} {s : List α} {f g : α → ℤ} {e : Tape}

@[simp] theorem total_nil (g : α → ℤ) : total [] g = 0 := rfl

@[simp] theorem total_cons (u : α) (s : List α) (g : α → ℤ) :
    total (u::s) g = g u + total s g := by simp [total]

theorem total_eq (h : ∀ u ∈ s, f u = g u) : total s f = total s g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_split (s : List α) (f g : α → ℤ) (k : ℤ) :
    total s f + k * total s g = total s (fun u => f u + k * g u) := by
  induction s with
  | nil => simp
  | cons u s ih =>
    rw [total_cons,total_cons,total_cons,←ih]
    ring

theorem slide_total (a b N x : ℕ) (s : List α) (g : α → ℕ → ℤ) :
    slide a b N x (fun i => total s (fun u => g u i)) = total s (fun u => slide a b N x (g u)) := by
  induction s with
  | nil => simp [slide]
  | cons u s ih => simp only [total_cons,slide_add,ih]

theorem slide_times (a b N x : ℕ) (k : ℤ) (f : ℕ → ℤ) :
    slide a b N x (fun i => k*f i) = k * slide a b N x f := by
  unfold slide
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem reach_bit (a b x p : ℕ) : reach a b x p = 0 ∨ reach a b x p = 1 := by
  unfold reach
  split <;> simp

theorem hit_bit (m x p : ℕ) : hit m x p = 0 ∨ hit m x p = 1 := by
  unfold hit
  split <;> simp

def edge (N d : ℕ) (far : Bool) : ℕ → ℤ := inStrip (if far then N-d else 0) d

theorem edge_far (h : d ≤ N) (i : ℕ) (hi : i < N) :
    edge N d true i = tailStep (N-d) i := by
  simp only [edge,if_true,inStrip,tailStep]
  split_ifs <;> omega

theorem edge_near (d i : ℕ) : edge N d false i = 1 - tailStep d i := by
  simp only [edge,Bool.false_eq_true,if_false,inStrip,tailStep]
  split_ifs <;> omega

theorem edge_empty (N i : ℕ) (far : Bool) : edge N 0 far i = 0 := by
  simp [edge,inStrip]

theorem slide_near (a b x : ℕ) (h : d ≤ N) :
    slide a b N x (edge N d false) = reach a b x 0 - reach a b x d := by
  simpa only [edge,Bool.false_eq_true,if_false,zero_add] using
    slide_strip (p:=0) (u:=d) (W:=N) a b x (by omega)

theorem slide_far (a b : ℕ) (hx : x < N) (h : d ≤ N) :
    slide a b N x (edge N d true) = reach a b x (N-d) := by
  have e : N-d+d = N := by omega
  simp only [edge,if_true,slide_strip a b x e.le,e,reach_zero a b hx,sub_zero]

def strip (a b : ℕ) (e : Piece) := inStrip e.start (width a b e.kind)

def aligned (a b y : ℕ) (e : Piece) := hit (other a b e.kind) y e.start

theorem strip_delta (cp : a.Coprime b) (sm : y < a*b) (f : Piece) :
    reach a b y f.start - reach a b y (f.start+width a b f.kind) =
      aligned a b y f := by
  unfold aligned
  cases hk : f.kind
  · exact reach_diff cp sm _
  · exact reach_other cp sm _

theorem slide_strip_hit (cp : a.Coprime b) (sm : y < a*b) (f : Piece)
    (fit : f.start + width a b f.kind ≤ H) :
    slide a b H y (strip a b f) = aligned a b y f := by
  rw [strip,slide_strip a b y fit,strip_delta cp sm]

theorem Proper.fit (h : Proper a b W H e) {f : Contact} (hf : f ∈ e.contacts) :
    f.face.start + width a b f.face.kind ≤ W := by
  cases hw : e.wall with
  | false =>
    have mem : f.face ∈ e.contacts.map Contact.face := List.mem_map.mpr ⟨f,hf,rfl⟩
    exact ((h.fills hw).locate mem).2.trans (Nat.sub_le _ _)
  | true => rw [(h.empty hw).2.2] at hf; simp at hf

theorem Proper.base (h : Proper a b W H e) (hw : e.wall = false) (hx : x < W) :
    edge W e.low.extent false x + edge W e.high.extent true x +
      total e.contacts (fun f => strip a b f.face x) = 1 := by
  have image (s : List Contact) :
      total s (fun f => strip a b f.face x) = raster a b (s.map Contact.face) x := by
    induction s with
    | nil => rfl
    | cons f t ih => rw [total_cons,List.map_cons,raster,ih]; rfl
  rw [edge_near,edge_far h.high x hx,image]
  have val := (h.fills hw).raster_eq x
  omega

/-- The row produced by selecting a collection of footprints. -/
def selected (s : List α) (take : α → Bool) (shape : α → Piece) :=
  (s.filter take).map shape

theorem selected_sum (a b x : ℕ) (s : List α) (take : α → Bool) (shape : α → Piece) :
    raster a b (selected s take shape) x =
      total s (fun u => if take u then strip a b (shape u) x else 0) := by
  induction s with
  | nil => rfl
  | cons u r ih =>
    unfold selected at *
    by_cases h : take u = true <;> simp [List.filter_cons,h,raster,total_cons,ih,strip]

theorem selected_fit {take : α → Bool} {shape : α → Piece}
    (h : ∀ u ∈ s, (shape u).start + width a b (shape u).kind ≤ W) :
    Fitted a b W (selected s take shape) := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  exact h u (List.mem_filter.mp hu).1

end
end Section
end PalletLoading.Cells
