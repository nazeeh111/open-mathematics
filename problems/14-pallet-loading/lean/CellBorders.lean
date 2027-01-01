import CellTapes

/-!
On a vertical side the transformed horizontal footprint is a single
end exclusion, either a selected contact or one of the two corners.
No choice of interleaving is made by this argument.
-/
namespace PalletLoading.Cells.Section
noncomputable section

def live (a b y : ℕ) (s : List Contact) : List Contact :=
  s.filter fun f => aligned a b y f.face == 1

def border (a b y : ℕ) (e : Tape) : ℕ :=
  if e.wall then 0 else
    match live a b y e.contacts with
    | [] => if reach a b y e.low.extent = 0 then e.low.depth else e.high.depth
    | f::_ => f.depth

def sideRun (a b W x : ℕ) (far : Bool) (e : Tape) (j : ℕ) : ℤ :=
  total e.contacts (fun f => edge W f.depth far x * strip a b f.face j)

def sidePanel (a b W H x : ℕ) (far : Bool) (e : Tape) (j : ℕ) : ℤ :=
  sideRun a b W x far e j +
    edge W e.low.depth far x * edge H e.low.extent false j +
    edge W e.high.depth far x * edge H e.high.extent true j

variable {a b W H x y p q : ℕ} {s : List Contact} {e : Tape}

theorem border_fits (h : Proper a b H W e) (y : ℕ) : border a b y e ≤ W := by
  unfold border
  split
  · exact Nat.zero_le _
  · cases hs : live a b y e.contacts with
    | nil =>
      change (if reach a b y e.low.extent = 0 then e.low.depth else e.high.depth) ≤ W
      split
      · exact h.front
      · exact h.back
    | cons f r =>
      have mem : f ∈ live a b y e.contacts := by rw [hs]; exact List.mem_cons_self
      exact h.depth _ (List.mem_filter.mp mem).1

theorem live_count (cp : a.Coprime b) (sm : y < a*b)
    (line : Line a b p q (s.map Contact.face)) :
    ((live a b y s).length : ℤ) = reach a b y p - reach a b y q := by
  induction s generalizing p with
  | nil =>
    cases line
    simp [live]
  | cons f u ih =>
    cases line with
    | cons _ tail =>
      have step := strip_delta cp sm f.face
      have old := ih tail
      unfold live at old ⊢
      rcases hit_bit (other a b f.face.kind) y f.face.start with zero|one
      · change aligned a b y f.face = 0 at zero
        simp only [List.filter_cons,zero]
        simp
        omega
      · change aligned a b y f.face = 1 at one
        simp only [List.filter_cons,one]
        simp
        omega

theorem slide_side (h : Proper a b H W e) (cp : a.Coprime b) (sm : y < a*b)
    (x : ℕ) (far : Bool) :
    slide a b H y (sideRun a b W x far e) =
      total (live a b y e.contacts) (fun f => edge W f.depth far x) := by
  unfold sideRun
  rw [slide_total]
  have pick (s : List Contact) :
      total (live a b y s) (fun f => edge W f.depth far x) =
      total s (fun f => edge W f.depth far x * aligned a b y f.face) := by
    induction s with
    | nil => rfl
    | cons f s ih =>
      unfold live at ih ⊢
      rcases hit_bit (other a b f.face.kind) y f.face.start with zero|one
      · change aligned a b y f.face = 0 at zero
        simp [List.filter_cons,zero,ih]
      · change aligned a b y f.face = 1 at one
        simp [List.filter_cons,one,ih]
  rw [pick]
  apply total_eq
  intro f hf
  rw [slide_times,slide_strip_hit cp sm _ (h.fit hf)]

theorem panel_balance (h : Proper a b H W e) (cp : a.Coprime b) (sm : y < a*b)
    (x : ℕ) (far : Bool) :
    total (live a b y e.contacts) (fun f => edge W f.depth far x) +
      edge W e.low.depth far x * (1 - reach a b y e.low.extent) +
      edge W e.high.depth far x * reach a b y (H-e.high.extent) =
    edge W (border a b y e) far x := by
  cases hw : e.wall with
  | true =>
    obtain ⟨l,r,s⟩ := h.empty hw
    simp [l,r,s,live,edge_empty,border,hw]
  | false =>
    have count := live_count cp sm (h.fills hw)
    simp only [border,hw,Bool.false_eq_true,if_false]
    cases hs : live a b y e.contacts with
    | nil =>
      rw [hs] at count
      simp only [List.length_nil,Int.ofNat_zero] at count
      have same : reach a b y (H-e.high.extent) = reach a b y e.low.extent := by omega
      rcases reach_bit a b y e.low.extent with off|on
      · simp [same,off]
      · simp [same,on]
    | cons f r =>
      rw [hs] at count
      simp only [List.length_cons,Int.ofNat_add,Int.ofNat_one] at count
      have lo := reach_bit a b y e.low.extent
      have hi := reach_bit a b y (H-e.high.extent)
      have low : reach a b y e.low.extent = 1 := by omega
      have high : reach a b y (H-e.high.extent) = 0 := by omega
      have tail : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [low,high,tail]

theorem slide_panel (h : Proper a b H W e) (cp : a.Coprime b) (sm : y < a*b)
    (inside : y < H) (x : ℕ) (far : Bool) :
    slide a b H y (sidePanel a b W H x far e) +
      (1 - reach a b y 0) * edge W e.low.depth far x =
      edge W (border a b y e) far x := by
  unfold sidePanel
  rw [slide_add,slide_add,slide_side h cp sm,
      slide_times,slide_near a b y h.low,slide_times,slide_far a b inside h.high,
      ←panel_balance h cp sm]
  ring

end
end PalletLoading.Cells.Section
