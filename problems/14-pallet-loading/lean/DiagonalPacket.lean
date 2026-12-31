import GridCertificate
import CentralBoard

/-!
# Diagonal packets with indexed tile positions

A zero-based index selects a slot, then a tile in that slot by division
and remainder. All dimensions and coordinates are natural numbers.
The construction works for arbitrary positive C = a * l and D = b * h.
The two one-unit discrepancies of the packet lemma are special cases.
-/

namespace PalletLoading.DiagonalPacket
open Grids Lines

variable {C D m i j u v a b l h n t z : ℕ}

/-- Width of the board. Interchanging C and D gives its height. -/
def side (m C D : ℕ) := (m-1)*C + D

/-- One exceptional interval of length D at position i among intervals
    of length C. This formula needs no signed subtraction. -/
def start (C D i j : ℕ) := if j ≤ i then j*C else (j-1)*C + D
def span (C D i j : ℕ) := if j = i then D else C

/-- The offset used by the paper, valid also when D is smaller than C. -/
theorem signed_start (C D i j : ℕ) :
    (start C D i j : ℤ) = (j : ℤ)*C + (if j > i then (D : ℤ)-C else 0) := by
  by_cases hji : j ≤ i
  · simp [start, hji, not_lt.mpr hji]
  · have e : (j-1)*C + C = j*C := by
      rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    rw [start, if_neg hji, if_pos (show j > i by omega)]
    have ej : (((j-1)*C : ℕ) : ℤ) + (C : ℤ) = (j : ℤ)*C := by
      exact_mod_cast e
    rw [Nat.cast_add]
    omega

theorem start_next (C D i j : ℕ) :
    start C D i j + span C D i j = start C D i (j+1) := by
  rcases lt_trichotomy j i with lt | eq | gt
  · simp [start, span, lt.le, lt.ne, show j+1 ≤ i by omega, Nat.succ_mul]
  · subst j
    simp [start, span]
  · have e : (j-1)*C + C = j*C := by
      rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    simp only [start, span, if_neg (not_le.mpr gt), if_neg (Ne.symm gt.ne),
      if_neg (show ¬ j+1 ≤ i by omega), Nat.add_sub_cancel]
    omega

theorem start_mono (C D i : ℕ) : Monotone (start C D i) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [← start_next]
  exact Nat.le_add_right _ _

/-- At the last cut every row reaches the same right wall. -/
private theorem cap (C D : ℕ) (hi : i < m) (hj : j < m) :
    start C D i j + span C D i j ≤ side m C D := by
  rw [start_next]
  have bound := start_mono C D i (show j+1 ≤ m from hj)
  simpa only [start, side, if_neg (not_le.mpr hi)] using bound

def slot (C D i j : ℕ) : Box :=
  ⟨start C D i j, start D C j i, span C D i j, span D C j i⟩

theorem slot_inside (C D : ℕ) (hi : i < m) (hj : j < m) :
    Within (side m C D) (side m D C) (slot C D i j) :=
  ⟨cap C D hi hj, cap D C hj hi⟩

private theorem lower_start (hCD : C ≤ D) (i j : ℕ) : j*C ≤ start C D i j := by
  unfold start
  split
  · exact le_rfl
  · have e : (j-1)*C + C = j*C := by
      rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    omega

private theorem upper_start (hDC : D ≤ C) (i j : ℕ) : start C D i j ≤ j*C := by
  unfold start
  split
  · exact le_rfl
  · have e : (j-1)*C + C = j*C := by
      rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    omega

/-- With D at least C, a move to a later column separates two boxes
    horizontally except possibly when the first is on or below the
    diagonal and the second on or above it. In that case use height. -/
private theorem across (hCD : C ≤ D) (hj : j < v) (i u : ℕ) :
    start C D i (j+1) ≤ start C D u v ∨
      start D C j (i+1) ≤ start D C v u := by
  by_cases lft : j < i
  · left
    rw [start, if_pos (show j+1 ≤ i from lft)]
    exact le_trans (Nat.mul_le_mul_right C hj) (lower_start hCD u v)
  by_cases rgt : u < v
  · left
    rw [start, if_neg (show ¬ j+1 ≤ i by omega), start, if_neg (not_le.mpr rgt)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right C (by omega)) D
  · right
    have h₁ : i+1 ≤ v := by omega
    have h₂ : v ≤ u := by omega
    calc
      _ ≤ (i+1)*D := upper_start hCD j (i+1)
      _ ≤ v*D := Nat.mul_le_mul_right D h₁
      _ = start D C v v := by simp [start]
      _ ≤ _ := start_mono D C v h₂

private theorem apart_ordered (hCD : C ≤ D) (ne : i ≠ u ∨ j ≠ v) :
    Apart (slot C D i j) (slot C D u v) := by
  simp only [Apart, slot, start_next]
  rcases lt_trichotomy j v with hj | eq | hv
  · rcases across hCD hj i u with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
  · subst v
    rcases lt_or_gt_of_ne (ne.resolve_right (not_not.mpr rfl)) with lt | gt
    · exact .inr (.inr (.inl (start_mono D C j (show i+1 ≤ u from lt))))
    · exact .inr (.inr (.inr (start_mono D C j (show u+1 ≤ i from gt))))
  · rcases across hCD hv u i with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- Pairwise separation for both choices of the small sign. -/
theorem slot_apart (C D : ℕ) (ne : i ≠ u ∨ j ≠ v) :
    Apart (slot C D i j) (slot C D u v) := by
  rcases le_total C D with h | h
  · exact apart_ordered h ne
  · rcases apart_ordered h ne.symm with hx | hx | hy | hy
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr hx))
    · exact .inl hy
    · exact .inr (.inl hy)


/-! ## Explicit row order inside a rectangular grid -/

structure ArrayGrid where
  x : ℕ
  y : ℕ
  cols : ℕ
  rows : ℕ
  dx : ℕ
  dy : ℕ

def ArrayGrid.rect (g : ArrayGrid) : Box :=
  ⟨g.x, g.y, g.cols*g.dx, g.rows*g.dy⟩

def ArrayGrid.read (g : ArrayGrid) (t : ℕ) : Box :=
  ⟨g.x + t%g.cols*g.dx, g.y + t/g.cols*g.dy, g.dx, g.dy⟩

/-- Containment in an arbitrary translated rectangle. -/
def Inside (p q : Box) : Prop := q.x ≤ p.x ∧ q.y ≤ p.y ∧
  p.x + p.w ≤ q.x + q.w ∧ p.y + p.h ≤ q.y + q.h

private theorem cell_end (x w : ℕ) (hij : i < j) : x+i*w+w ≤ x+j*w := by
  have h := Nat.mul_le_mul_right w hij
  rw [Nat.succ_mul] at h
  omega

theorem ArrayGrid.read_inside (g : ArrayGrid) (ht : t < g.cols*g.rows) :
    Inside (g.read t) g.rect := by
  have hc : 0 < g.cols := Nat.pos_of_ne_zero (fun e => by simp [e] at ht)
  have hr : t/g.cols < g.rows := (Nat.div_lt_iff_lt_mul hc).mpr (by rwa [Nat.mul_comm])
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _,
    cell_end _ _ (Nat.mod_lt t hc), cell_end _ _ hr⟩

theorem ArrayGrid.read_apart (g : ArrayGrid) (ne : t ≠ z) :
    Apart (g.read t) (g.read z) := by
  rcases lt_trichotomy (t%g.cols) (z%g.cols) with h | same | h
  · exact .inl (cell_end _ _ h)
  · rcases lt_trichotomy (t/g.cols) (z/g.cols) with h | eq | h
    · exact .inr (.inr (.inl (cell_end _ _ h)))
    · have e := Nat.mod_add_div t g.cols
      rw [same, eq, Nat.mod_add_div] at e
      exact (ne e.symm).elim
    · exact .inr (.inr (.inr (cell_end _ _ h)))
  · exact .inr (.inl (cell_end _ _ h))

private theorem inner_separation {p q r s : Box} (hp : Inside p r) (hq : Inside q s)
    (sep : Apart r s) : Apart p q := by
  unfold Inside at hp hq
  unfold Apart at sep ⊢
  omega

/-- One grid per slot. On the diagonal there are h columns of width b
    and l rows of height a. Off it there are l columns of width a and
    h rows of height b. -/
def grid (a b l h i j : ℕ) : ArrayGrid :=
  let x := start (a*l) (b*h) i j
  let y := start (b*h) (a*l) j i
  if i = j then ⟨x, y, h, l, b, a⟩ else ⟨x, y, l, h, a, b⟩

theorem grid_rect (a b l h i j : ℕ) : (grid a b l h i j).rect = slot (a*l) (b*h) i j := by
  by_cases eq : i = j
  · subst j
    simp [ArrayGrid.rect, grid, slot, span, Nat.mul_comm]
  · simp [ArrayGrid.rect, grid, slot, span, eq, Ne.symm eq, Nat.mul_comm]

theorem grid_size (a b l h i j : ℕ) :
    (grid a b l h i j).cols * (grid a b l h i j).rows = l*h := by
  by_cases eq : i = j <;> simp [grid, eq, Nat.mul_comm]

/-- Slots are read by rows, with a second row order within the grid. -/
def tile (a b l h m t : ℕ) : Box :=
  let q := t/(l*h)
  (grid a b l h (q/m) (q%m)).read (t%(l*h))

def count (m l h : ℕ) := m*m*(l*h)

theorem tile_shape (a b l h m t : ℕ) :
    ((tile a b l h m t).w = a ∧ (tile a b l h m t).h = b) ∨
    ((tile a b l h m t).w = b ∧ (tile a b l h m t).h = a) := by
  unfold tile
  dsimp only [ArrayGrid.read, grid]
  split <;> simp

theorem in_slot (a b m t : ℕ) (hl : 0 < l) (hh : 0 < h) :
    Inside (tile a b l h m t)
      (slot (a*l) (b*h) (t/(l*h)/m) (t/(l*h)%m)) := by
  rw [← grid_rect]
  apply ArrayGrid.read_inside
  rw [grid_size]
  exact Nat.mod_lt _ (Nat.mul_pos hl hh)

theorem tile_inside (a b : ℕ) (hl : 0 < l) (hh : 0 < h) (hm : 0 < m)
    (ht : t < count m l h) :
    Within (side m (a*l) (b*h)) (side m (b*h) (a*l)) (tile a b l h m t) := by
  have hi : t/(l*h)/m < m := (Nat.div_lt_iff_lt_mul hm).mpr
    ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hl hh)).mpr ht)
  have hj := Nat.mod_lt (t/(l*h)) hm
  have f := slot_inside (a*l) (b*h) hi hj
  have g := in_slot a b m t hl hh
  exact ⟨g.2.2.1.trans f.1, g.2.2.2.trans f.2⟩

theorem tile_apart (a b m : ℕ) (hl : 0 < l) (hh : 0 < h) (ne : t ≠ z) :
    Apart (tile a b l h m t) (tile a b l h m z) := by
  by_cases q : t/(l*h) = z/(l*h)
  · have off : t%(l*h) ≠ z%(l*h) := by
      intro e
      have k := Nat.mod_add_div t (l*h)
      rw [e, q, Nat.mod_add_div] at k
      exact ne k.symm
    simp only [tile, q]
    exact ArrayGrid.read_apart _ off
  · apply inner_separation (in_slot a b m t hl hh) (in_slot a b m z hl hh)
    apply slot_apart
    by_cases hi : t/(l*h)/m = z/(l*h)/m
    · right
      intro hj
      have k := Nat.mod_add_div (t/(l*h)) m
      rw [hj, hi, Nat.mod_add_div] at k
      exact q k.symm
    · exact .inl hi

/-- The first n explicitly indexed tiles fit. No sign condition is
    needed for this existence direction. -/
theorem real_packs (a b : ℕ) (hl : 0 < l) (hh : 0 < h) (hm : 0 < m)
    (want : n ≤ count m l h) :
    RealPacks (side m (a*l) (b*h)) (side m (b*h) (a*l)) a b n := by
  let p (i : Fin n) := tile a b l h m i.val
  apply real_iff_nat.mpr
  refine ⟨fun i => (p i).w, fun i => (p i).h, fun i => (p i).x, fun i => (p i).y,
    fun i => tile_shape a b l h m i.val, ?_, ?_⟩
  · intro i
    exact tile_inside a b hl hh hm (lt_of_lt_of_le i.isLt want)
  · intro i j ne
    exact tile_apart a b m hl hh (show i.val ≠ j.val from fun h => ne (Fin.ext h))

#print axioms signed_start
#print axioms slot_inside
#print axioms slot_apart
#print axioms grid_rect
#print axioms grid_size
#print axioms tile_shape
#print axioms tile_inside
#print axioms tile_apart
#print axioms real_packs


/-! ## Signed walls, integer scaling and the area test -/

variable {A B g δ : ℕ} {s : ℤ}

theorem side_signed (C D : ℕ) (hm : 0 < m) :
    (side m C D : ℤ) = (m : ℤ)*C + ((D : ℤ)-C) := by
  have he : start C D 0 m = side m C D := by
    simp only [start, side, if_neg (not_le.mpr hm)]
  rw [← he, signed_start, if_pos hm]

private theorem walls (hm : 0 < m) (step : (D : ℤ) = (C : ℤ) + s)
    (hw : (A : ℤ) = (m : ℤ)*C + s) (hh : (B : ℤ) = (m : ℤ)*D - s) :
    A = side m C D ∧ B = side m D C := by
  have left := side_signed C D hm
  have right := side_signed D C hm
  omega

/-- This statement uses the signed wall formulas directly, even for a
    step other than one. Set s to 1 or -1 for the two packet signs. -/
theorem signed_real (hl : 0 < l) (hh : 0 < h) (hm : 0 < m)
    (step : ((b*h : ℕ) : ℤ) = ((a*l : ℕ) : ℤ) + s)
    (hw : (A : ℤ) = (m : ℤ)*(a*l : ℕ) + s)
    (ht : (B : ℤ) = (m : ℤ)*(b*h : ℕ) - s)
    (want : n ≤ m^2*l*h) : RealPacks A B a b n := by
  obtain ⟨rfl, rfl⟩ := walls hm step hw ht
  apply real_packs a b hl hh hm
  simpa only [count, pow_two, Nat.mul_assoc] using want

/-- Coordinates in original units after taking a common positive scale. -/
def scaled (g : ℕ) (p : Box) : Box := ⟨g*p.x, g*p.y, g*p.w, g*p.h⟩

theorem scaled_inside (hw : g*side m (a*l) (b*h) ≤ A)
    (ht : g*side m (b*h) (a*l) ≤ B) (hl : 0 < l) (hh : 0 < h) (hm : 0 < m)
    (ok : t < count m l h) : Within A B (scaled g (tile a b l h m t)) := by
  have fit := tile_inside a b hl hh hm ok
  simp only [Within, scaled, ← Nat.mul_add]
  exact ⟨(Nat.mul_le_mul_left g fit.1).trans hw, (Nat.mul_le_mul_left g fit.2).trans ht⟩

theorem scaled_apart (a b m g : ℕ) (hl : 0 < l) (hh : 0 < h) (ne : t ≠ z) :
    Apart (scaled g (tile a b l h m t)) (scaled g (tile a b l h m z)) := by
  simp only [Apart, scaled, ← Nat.mul_add]
  exact (tile_apart a b m hl hh ne).imp (Nat.mul_le_mul_left g)
    (Or.imp (Nat.mul_le_mul_left g) (Or.imp (Nat.mul_le_mul_left g) (Nat.mul_le_mul_left g)))

/-- Even with extra wall space, the same explicitly scaled positions work. -/
theorem scaled_real (hw : g*side m (a*l) (b*h) ≤ A)
    (ht : g*side m (b*h) (a*l) ≤ B) (hl : 0 < l) (hh : 0 < h) (hm : 0 < m)
    (want : n ≤ count m l h) : RealPacks A B (g*a) (g*b) n := by
  let p (i : Fin n) := scaled g (tile a b l h m i.val)
  apply real_iff_nat.mpr
  refine ⟨fun i => (p i).w, fun i => (p i).h, fun i => (p i).x, fun i => (p i).y,
    ?_, ?_, ?_⟩
  · intro i
    rcases tile_shape a b l h m i.val with ⟨w, d⟩ | ⟨w, d⟩
    · exact .inl ⟨congrArg (g*·) w, congrArg (g*·) d⟩
    · exact .inr ⟨congrArg (g*·) w, congrArg (g*·) d⟩
  · intro i
    exact scaled_inside hw ht hl hh hm (lt_of_lt_of_le i.isLt want)
  · intro i j ne
    exact scaled_apart a b m g hl hh (show i.val ≠ j.val from fun h => ne (Fin.ext h))

private theorem area_identity (hm : 0 < m) (step : D = C+δ ∨ C = D+δ) :
    side m C D * side m D C = m*m*(C*D) + (m-1)*(δ*δ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rcases step with e | e <;> simp only [side, e, Nat.succ_sub_one] <;>
    rw [Nat.succ_eq_add_one] <;> ring

theorem area (hm : 0 < m) (step : b*h = a*l+δ ∨ a*l = b*h+δ) :
    side m (a*l) (b*h) * side m (b*h) (a*l) =
      count m l h * (a*b) + (m-1)*(δ*δ) := by
  rw [area_identity hm step]
  unfold count
  ring

/-- The area obstruction is for all packings, without restricting them
    to the indexed pattern. -/
theorem exact_count (hl : 0 < l) (hh : 0 < h) (hm : 0 < m)
    (step : b*h = a*l+δ ∨ a*l = b*h+δ) (small : (m-1)*(δ*δ) < a*b) :
    RealPacks (side m (a*l) (b*h)) (side m (b*h) (a*l)) a b n ↔ n ≤ count m l h := by
  refine ⟨?_, real_packs a b hl hh hm⟩
  intro fit
  have cap' := Central.area_le fit
  rw [area hm step] at cap'
  by_contra bad
  have big := Nat.mul_le_mul_right (a*b) (show count m l h + 1 ≤ n by omega)
  rw [Nat.succ_mul] at big
  omega

theorem signed_exact (hl : 0 < l) (hh : 0 < h) (hm : 0 < m) (sign : s = 1 ∨ s = -1)
    (step : ((b*h : ℕ) : ℤ) = ((a*l : ℕ) : ℤ) + s)
    (hw : (A : ℤ) = (m : ℤ)*(a*l : ℕ) + s)
    (ht : (B : ℤ) = (m : ℤ)*(b*h : ℕ) - s)
    (small : m-1 < a*b) : RealPacks A B a b n ↔ n ≤ m^2*l*h := by
  obtain ⟨rfl, rfl⟩ := walls hm step hw ht
  have hstep : b*h = a*l+1 ∨ a*l = b*h+1 := by omega
  simpa only [count, pow_two, Nat.mul_assoc] using
    (exact_count (n := n) hl hh hm hstep (by simpa using small))

/-- The scaled walls may include any remainder smaller than g. -/
theorem original_exact (hg : 0 < g) (hl : 0 < l) (hh : 0 < h) (hm : 0 < m)
    (hw : A/g = side m (a*l) (b*h)) (ht : B/g = side m (b*h) (a*l))
    (step : b*h = a*l+1 ∨ a*l = b*h+1) (small : m-1 < a*b) :
    RealPacks A B (g*a) (g*b) n ↔ n ≤ m^2*l*h := by
  rw [normalize_factor hg (dvd_mul_right g a) (dvd_mul_right g b), hw, ht,
    Nat.mul_div_cancel_left a hg, Nat.mul_div_cancel_left b hg]
  simpa only [count, pow_two, Nat.mul_assoc] using
    (exact_count (n := n) hl hh hm step (by simpa using small))

#print axioms signed_real
#print axioms scaled_real
#print axioms area
#print axioms exact_count
#print axioms signed_exact
#print axioms original_exact


/-! ## Exact locations of the vacancies -/

open Finset

/-- When C is at most D, the square between consecutive diagonal slots
    numbered r and r+1 starts at ((r+1)C,rD+C). -/
def upperHole (C D r : ℕ) : Box :=
  ⟨(r+1)*C, r*D+C, D-C, D-C⟩

/-- For a negative step transpose the preceding square. -/
def hole (C D r : ℕ) : Box :=
  if C ≤ D then upperHole C D r else Grids.turn (upperHole D C r)

private theorem swap_apart {p q : Box} (h : Apart p q) :
    Apart (Grids.turn p) (Grids.turn q) := by
  simp only [Apart, Grids.turn] at h ⊢
  omega

private theorem upper_inside (hCD : C ≤ D) (hi : i < m-1) :
    Within (side m C D) (side m D C) (upperHole C D i) := by
  have x := Nat.mul_le_mul_right C (Nat.le_of_lt hi)
  have y := Nat.mul_le_mul_right D hi
  simp only [Within, side, upperHole, Nat.succ_mul] at y ⊢
  omega

theorem hole_inside (C D : ℕ) (hi : i < m-1) :
    Within (side m C D) (side m D C) (hole C D i) := by
  unfold hole
  split
  · exact upper_inside (by assumption) hi
  · have ok := upper_inside (C := D) (D := C) (by omega) hi
    exact ⟨ok.2, ok.1⟩

private theorem upper_order (hCD : C ≤ D) (lt : i < j) :
    (upperHole C D i).y + (upperHole C D i).h ≤ (upperHole C D j).y := by
  have le := Nat.mul_le_mul_right D lt
  rw [Nat.succ_mul] at le
  simp only [upperHole]
  omega

private theorem upper_apart (hCD : C ≤ D) (ne : i ≠ j) :
    Apart (upperHole C D i) (upperHole C D j) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact .inr (.inr (.inl (upper_order hCD lt)))
  · exact .inr (.inr (.inr (upper_order hCD gt)))

theorem hole_apart (C D : ℕ) (ne : i ≠ j) :
    Apart (hole C D i) (hole C D j) := by
  by_cases hCD : C ≤ D
  · simp only [hole, if_pos hCD]
    exact upper_apart hCD ne
  · simp only [hole, if_neg hCD]
    exact swap_apart (upper_apart (by omega) ne)

private theorem upper_excluded (hCD : C ≤ D) (i j r : ℕ) :
    Apart (slot C D i j) (upperHole C D r) := by
  simp only [Apart, slot, upperHole, start_next]
  by_cases hj : j ≤ r
  · by_cases hi : j < i
    · left
      rw [start, if_pos (show j+1 ≤ i from hi)]
      exact Nat.mul_le_mul_right C (by omega)
    · refine .inr (.inr (.inl ?_))
      calc
        _ ≤ start D C j (j+1) := start_mono D C j (by omega)
        _ = j*D+C := by simp [start]
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right D hj) C
  · by_cases hi : i < j
    · refine .inr (.inl ?_)
      have le := Nat.mul_le_mul_right C (show r ≤ j-1 by omega)
      rw [start, if_neg (not_le.mpr hi), Nat.succ_mul]
      omega
    · refine .inr (.inr (.inr ?_))
      have le := Nat.mul_le_mul_right D (show r+1 ≤ j by omega)
      rw [Nat.succ_mul] at le
      exact le_trans (show r*D+C+(D-C) ≤ j*D by omega) (by
        have hji : j ≤ i := by omega
        simpa only [start, if_pos le_rfl] using start_mono D C j hji)

theorem slot_excludes_hole (C D i j r : ℕ) :
    Apart (slot C D i j) (hole C D r) := by
  unfold hole
  split
  · exact upper_excluded (by assumption) i j r
  · exact swap_apart (upper_excluded (C := D) (D := C) (by omega) j i r)

private theorem cells_apart {p q : Box} (hsep : Apart p q) :
    Disjoint p.cells q.cells := by
  rw [disjoint_left]
  intro v hv hw
  simp only [Box.cells, Box.xs, Box.ys, mem_product, axis_mem] at hv hw
  unfold Apart at hsep
  omega

def full (a b l h m : ℕ) (r : Fin (count m l h)) := tile a b l h m r.val
def vacancies (C D m : ℕ) (r : Fin (m-1)) := hole C D r.val

theorem full_good (a b : ℕ) (hl : 0 < l) (hh : 0 < h) (hm : 0 < m) :
    Good (full a b l h m) (side m (a*l) (b*h)) (side m (b*h) (a*l)) a b := by
  refine ⟨fun i => tile_shape a b l h m i.val, ?_, ?_, ?_⟩
  · intro i x hx
    have fit := (tile_inside a b hl hh hm i.isLt).1
    simp only [Box.xs, full, axis_mem] at hx ⊢
    omega
  · intro i y hy
    have fit := (tile_inside a b hl hh hm i.isLt).2
    simp only [Box.ys, full, axis_mem] at hy ⊢
    omega
  · intro i j ne
    exact cells_apart (tile_apart a b m hl hh (show i.val ≠ j.val from fun e => ne (Fin.ext e)))

theorem vacancy_count (m : ℕ) (step : D = C+δ ∨ C = D+δ) :
    (cover (vacancies C D m)).card = (m-1)*(δ*δ) := by
  unfold cover
  rw [card_biUnion (by
    intro i _ j _ ne
    exact cells_apart (hole_apart C D (show i.val ≠ j.val from fun e => ne (Fin.ext e))))]
  have size (r : Fin (m-1)) : (vacancies C D m r).cells.card = δ*δ := by
    rw [Box.size]
    by_cases hCD : C ≤ D
    · simp only [vacancies, hole, if_pos hCD, upperHole, show D-C = δ by omega]
    · simp only [vacancies, hole, if_neg hCD, Grids.turn, upperHole, show C-D = δ by omega]
  rw [sum_congr rfl (fun r _ => size r)]
  simp

/-- These square holes are precisely the missing unit cells of the
    indexed packing. In the signed packet case every square is a unit. -/
theorem missing_eq (a b : ℕ) (hl : 0 < l) (hh : 0 < h) (hm : 0 < m) :
    missing (full a b l h m) (side m (a*l) (b*h)) (side m (b*h) (a*l)) =
      cover (vacancies (a*l) (b*h) m) := by
  symm
  apply eq_of_subset_of_card_le
  · intro pt hp
    obtain ⟨r, _, hr⟩ := mem_biUnion.mp hp
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · have fit := hole_inside (a*l) (b*h) r.isLt
      simp only [vacancies, Box.cells, Box.xs, Box.ys, mem_product, axis_mem, board] at hr ⊢
      unfold Within at fit
      omega
    · intro seen
      obtain ⟨i, _, hit⟩ := mem_biUnion.mp seen
      have inside := in_slot a b m i.val hl hh
      have avoid := slot_excludes_hole (a*l) (b*h) (i.val/(l*h)/m) (i.val/(l*h)%m) r.val
      have sep := inner_separation inside (show Inside (hole (a*l) (b*h) r.val)
          (hole (a*l) (b*h) r.val) from ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩) avoid
      exact disjoint_left.mp (cells_apart sep) hit hr
  · let gap := if a*l ≤ b*h then b*h-a*l else a*l-b*h
    have steps : b*h = a*l+gap ∨ a*l = b*h+gap := by
      unfold gap
      split <;> omega
    rw [(full_good a b hl hh hm).waste (area hm steps), vacancy_count m steps]

#print axioms hole_inside
#print axioms hole_apart
#print axioms slot_excludes_hole
#print axioms full_good
#print axioms vacancy_count
#print axioms missing_eq


/-! ## The opening example, its transpose and a scaled board -/

theorem figure_five (n : ℕ) : RealPacks 136 139 9 7 n ↔ n ≤ 300 :=
  signed_exact (l := 3) (h := 4) (m := 5) (s := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem figure_negative (n : ℕ) : RealPacks 139 136 7 9 n ↔ n ≤ 300 :=
  signed_exact (l := 4) (h := 3) (m := 5) (s := -1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem scaled_example (n : ℕ) : RealPacks 273 279 18 14 n ↔ n ≤ 300 :=
  original_exact (a := 9) (b := 7) (l := 3) (h := 4) (m := 5) (g := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

example : tile 9 7 3 4 5 0 = ⟨0, 0, 7, 9⟩ := rfl
example : tile 9 7 3 4 5 299 = ⟨129, 130, 7, 9⟩ := rfl
example : hole 27 28 0 = ⟨27, 27, 1, 1⟩ := rfl
example : hole 27 28 3 = ⟨108, 111, 1, 1⟩ := rfl

#print axioms figure_five
#print axioms figure_negative
#print axioms scaled_example

end PalletLoading.DiagonalPacket

