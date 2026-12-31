import DiagonalPacket

/-!
# Verification and indexed reading of lists of physical panels

A panel has precisely the fields of the physical record in
diagonal_packets.py. Its width and height are dx and dy. The diagonal
tiles have sides w and h. A grid is the case m = 1, when s is ignored.
All checks read only panel data. Tile positions are computed separately
by subtracting counts and reading just one grid or packet.
-/

namespace PalletLoading.PacketUnion
open Grids Lines DiagonalPacket

structure Panel where
  x : ℕ
  y : ℕ
  dx : ℕ
  dy : ℕ
  w : ℕ
  h : ℕ
  m : ℕ
  s : ℤ
  deriving Repr

variable {W H a b n i j g : ℕ} {p q : Panel} {ps : List Panel}

/-- Either orientation of the requested tile. -/
def Shape (a b u v : ℕ) : Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

namespace Panel

def box (p : Panel) : Box := ⟨p.x, p.y, p.dx, p.dy⟩

/-- The count used by the physical reader. Its subtraction and division
    are exact on valid panels, as proved below. -/
def capacity (p : Panel) : ℕ := (p.dx*p.dy - (p.m-1)) / (p.w*p.h)

/-- Multiplicities recovered by exact arithmetic on accepted records. -/
def rows (p : Panel) : ℕ :=
  (if p.m = 1 then p.dy else if p.s = 1 then p.dx - 1 else p.dx + 1) / p.m / p.h

def cols (p : Panel) : ℕ :=
  (if p.m = 1 then p.dx else if p.s = 1 then p.dy + 1 else p.dy - 1) / p.m / p.w

/-- For m > 1 these are the two signed unit steps of a packet.
    For m = 1 they allow any ordinary grid. -/
def Step (p : Panel) (C D : ℕ) : Prop :=
  p.m = 1 ∨ (p.s = 1 ∧ D = C+1) ∨ (p.s = -1 ∧ C = D+1)

/-- A certificate-independent description using actual grid dimensions.
    On a diagonal slot the grid has k columns and l rows. -/
structure Dimensions (p : Panel) (l k : ℕ) : Prop where
  rowPos : 0 < l
  colPos : 0 < k
  step : p.Step (p.h*l) (p.w*k)
  width : p.dx = side p.m (p.h*l) (p.w*k)
  height : p.dy = side p.m (p.w*k) (p.h*l)

/-- Local laws on a physical panel. These do not refer to the decoder. -/
structure Legal (W H a b : ℕ) (p : Panel) : Prop where
  wp : 0 < p.w
  hp : 0 < p.h
  mp : 0 < p.m
  orient : Shape a b p.w p.h
  fit : Within W H p.box
  grid : ∃ l k, p.Dimensions l k

/-- All dimensions and the exact sign are tested before accepting.
    The two recalculated lengths prevent loss through truncated division. -/
def check (W H a b : ℕ) (p : Panel) : Bool :=
  let C := p.h*p.rows
  let D := p.w*p.cols
  decide (0 < p.w ∧ 0 < p.h ∧ 0 < p.m ∧
    ((p.w = a ∧ p.h = b) ∨ (p.w = b ∧ p.h = a)) ∧
    p.x+p.dx ≤ W ∧ p.y+p.dy ≤ H ∧ 0 < p.rows ∧ 0 < p.cols ∧
    (p.m = 1 ∨ (p.s = 1 ∧ D = C+1) ∨ (p.s = -1 ∧ C = D+1)) ∧
    p.dx = side p.m C D ∧ p.dy = side p.m D C)

private theorem side_parts {m C D : ℕ} (hm : 0 < m) :
    side m C D + C = m*C + D := by
  have e : (m-1)*C+C = m*C := by
    rw [← Nat.succ_mul, show (m-1).succ = m by omega]
  unfold side
  omega

/-- Any legal choice of internal grid counts agrees with the one
    recovered from the fields. This proves uniqueness as well. -/
theorem Dimensions.recover {l k : ℕ} (d : p.Dimensions l k)
    (hw : 0 < p.w) (hh : 0 < p.h) (hm : 0 < p.m) :
    p.rows = l ∧ p.cols = k := by
  have x := side_parts (C := p.h*l) (D := p.w*k) hm
  have y := side_parts (C := p.w*k) (D := p.h*l) hm
  rw [← d.width] at x
  rw [← d.height] at y
  have lc : (if p.m = 1 then p.dy else if p.s = 1 then p.dx - 1 else p.dx + 1) =
      p.m*(p.h*l) := by
    by_cases m1 : p.m = 1
    · rw [if_pos m1, d.height]
      simp [side, m1]
    · rw [if_neg m1]
      rcases d.step.resolve_left m1 with ⟨s, h⟩ | ⟨s, h⟩
      · rw [if_pos s]
        omega
      · rw [if_neg (by omega)]
        omega
  have ld : (if p.m = 1 then p.dx else if p.s = 1 then p.dy + 1 else p.dy - 1) =
      p.m*(p.w*k) := by
    by_cases m1 : p.m = 1
    · rw [if_pos m1, d.width]
      simp [side, m1]
    · rw [if_neg m1]
      rcases d.step.resolve_left m1 with ⟨s, h⟩ | ⟨s, h⟩
      · rw [if_pos s]
        omega
      · rw [if_neg (by omega)]
        omega
  unfold rows cols
  rw [lc, ld, Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ hm,
    Nat.mul_div_cancel_left _ hh, Nat.mul_div_cancel_left _ hw]
  exact ⟨rfl, rfl⟩

theorem Legal.dim (h : p.Legal W H a b) : p.Dimensions p.rows p.cols := by
  obtain ⟨l, k, d⟩ := h.grid
  obtain ⟨hl, hk⟩ := d.recover h.wp h.hp h.mp
  rw [hl, hk]
  exact d

theorem check_iff : p.check W H a b = true ↔ p.Legal W H a b := by
  unfold check
  dsimp only
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨wp, hp, mp, orient, x, y, l, k, step, dx, dy⟩
    exact ⟨wp, hp, mp, orient, ⟨x, y⟩, p.rows, p.cols, l, k, step, dx, dy⟩
  · intro h
    exact ⟨h.wp, h.hp, h.mp, h.orient, h.fit.1, h.fit.2, h.dim.rowPos, h.dim.colPos,
      h.dim.step, h.dim.width, h.dim.height⟩

/-- The uncovered area in a packet is exactly m-1, also for a grid. -/
theorem Legal.area_eq (h : p.Legal W H a b) :
    p.dx*p.dy = DiagonalPacket.count p.m p.rows p.cols * (p.w*p.h) + (p.m-1) := by
  have d := h.dim
  rw [d.width, d.height]
  rcases d.step with one | ⟨_, plus⟩ | ⟨_, minus⟩
  · simp [one, side, DiagonalPacket.count]
    ring
  · have ar := DiagonalPacket.area (a := p.h) (b := p.w) (l := p.rows)
      (h := p.cols) (δ := 1) h.mp (Or.inl plus)
    simpa only [Nat.mul_one, Nat.mul_comm p.h p.w] using ar
  · have ar := DiagonalPacket.area (a := p.h) (b := p.w) (l := p.rows)
      (h := p.cols) (δ := 1) h.mp (Or.inr minus)
    simpa only [Nat.mul_one, Nat.mul_comm p.h p.w] using ar

theorem Legal.capacity_eq (h : p.Legal W H a b) :
    p.capacity = DiagonalPacket.count p.m p.rows p.cols := by
  unfold capacity
  rw [h.area_eq, Nat.add_sub_cancel, Nat.mul_div_cancel _ (Nat.mul_pos h.wp h.hp)]

/-- Place the local packet index in its own translated physical box. -/
def read (p : Panel) (i : ℕ) : Box :=
  let t := DiagonalPacket.tile p.h p.w p.rows p.cols p.m i
  ⟨p.x+t.x, p.y+t.y, t.w, t.h⟩

theorem Legal.shape (h : p.Legal W H a b) (i : ℕ) :
    Shape a b (p.read i).w (p.read i).h := by
  have t := tile_shape p.h p.w p.rows p.cols p.m i
  have d := h.orient
  simp only [read, Shape] at d ⊢
  omega

theorem Legal.inside (h : p.Legal W H a b) (hi : i < p.capacity) :
    Inside (p.read i) p.box := by
  rw [h.capacity_eq] at hi
  have f := tile_inside p.h p.w h.dim.rowPos h.dim.colPos h.mp hi
  rw [← h.dim.width, ← h.dim.height] at f
  simp only [Within] at f
  simp only [Inside, read, box]
  omega

theorem Legal.separate (h : p.Legal W H a b) (hne : i ≠ j) :
    Apart (p.read i) (p.read j) := by
  have t := tile_apart p.h p.w p.m h.dim.rowPos h.dim.colPos hne
  simp only [Apart, read] at t ⊢
  omega

end Panel

#print axioms Panel.check_iff
#print axioms Panel.Legal.area_eq
#print axioms Panel.Legal.capacity_eq
#print axioms Panel.Legal.inside
#print axioms Panel.Legal.separate


/-! ## A list checker and its mathematical specification -/

/-- Pairwise testing takes one comparison per unordered panel pair. -/
def separated : List Panel → Bool
  | [] => true
  | p :: ps =>
    ps.all (fun q => decide (p.x+p.dx ≤ q.x ∨ q.x+q.dx ≤ p.x ∨
      p.y+p.dy ≤ q.y ∨ q.y+q.dy ≤ p.y)) && separated ps

def total (ps : List Panel) : ℕ := (ps.map Panel.capacity).sum

/-- The geometric part of the certificate laws, independent of n. -/
structure Layout (W H a b : ℕ) (ps : List Panel) : Prop where
  localFit : ∀ p ∈ ps, p.Legal W H a b
  apart : ps.Pairwise (fun p q => Apart p.box q.box)

/-- For direct use on a board in a specified orientation and unit system.
    Empty requests are allowed in this interface. -/
def accept (W H a b n : ℕ) (ps : List Panel) : Bool :=
  decide (0 < a ∧ 0 < b) && ps.all (Panel.check W H a b) &&
    separated ps && decide (n ≤ total ps)

theorem separated_iff :
    separated ps = true ↔ ps.Pairwise (fun p q => Apart p.box q.box) := by
  induction ps with
  | nil => simp [separated]
  | cons p ps ih =>
    simp only [separated, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.pairwise_cons, ih, Apart, Panel.box]

theorem accept_iff : accept W H a b n ps = true ↔
    0 < a ∧ 0 < b ∧ Layout W H a b ps ∧ n ≤ total ps := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Panel.check_iff, separated_iff]
  constructor
  · rintro ⟨⟨⟨⟨ha, hb⟩, legal⟩, sep⟩, enough⟩
    exact ⟨ha, hb, ⟨legal, sep⟩, enough⟩
  · rintro ⟨ha, hb, lay, enough⟩
    exact ⟨⟨⟨⟨ha, hb⟩, lay.localFit⟩, lay.apart⟩, enough⟩

/-- Total function for internal use. Only indices below total are valid.
    The public reader below guards the index and checks the certificate. -/
def readAt : List Panel → ℕ → Box
  | [], _ => ⟨0, 0, 0, 0⟩
  | p :: ps, i => if i < p.capacity then p.read i else readAt ps (i-p.capacity)

private theorem head_tail (lay : Layout W H a b (p :: ps)) :
    p.Legal W H a b ∧ (∀ q ∈ ps, Apart p.box q.box) ∧ Layout W H a b ps :=
  ⟨lay.localFit p (List.mem_cons_self ..), (List.pairwise_cons.mp lay.apart).1,
    fun q h => lay.localFit q (List.mem_cons_of_mem p h),
    (List.pairwise_cons.mp lay.apart).2⟩

private theorem after_head (hi : i < total (p :: ps)) (hi' : ¬ i < p.capacity) :
    i-p.capacity < total ps := by
  simp only [total, List.map_cons, List.sum_cons] at hi ⊢
  omega

/-- An indexed tile is in the envelope of a panel from this very list. -/
theorem Layout.locate (lay : Layout W H a b ps) (hi : i < total ps) :
    ∃ p ∈ ps, Inside (readAt ps i) p.box ∧
      Shape a b (readAt ps i).w (readAt ps i).h := by
  induction ps generalizing i with
  | nil => simp [total] at hi
  | cons p ps ih =>
    obtain ⟨ok, _, tail⟩ := head_tail lay
    by_cases here : i < p.capacity
    · rw [readAt, if_pos here]
      exact ⟨p, List.mem_cons_self .., ok.inside here, ok.shape i⟩
    · rw [readAt, if_neg here]
      obtain ⟨q, hq, inside, shape⟩ := ih tail (after_head hi here)
      exact ⟨q, List.mem_cons_of_mem p hq, inside, shape⟩

private theorem apart_inside {x y P Q : Box}
    (sep : Apart P Q) (a1 : Inside x P) (a2 : Inside y Q) : Apart x y := by
  unfold Inside at a1 a2
  unfold Apart at sep ⊢
  omega

private theorem reverse {x y : Box} (sep : Apart x y) : Apart y x := by
  unfold Apart at *
  omega

theorem Layout.separate (lay : Layout W H a b ps) (hi : i < total ps)
    (hj : j < total ps) (ne : i ≠ j) : Apart (readAt ps i) (readAt ps j) := by
  induction ps generalizing i j with
  | nil => simp [total] at hi
  | cons p ps ih =>
    obtain ⟨ok, sep, tail⟩ := head_tail lay
    rw [readAt, readAt]
    by_cases u : i < p.capacity
    · rw [if_pos u]
      by_cases v : j < p.capacity
      · rw [if_pos v]
        exact ok.separate ne
      · rw [if_neg v]
        obtain ⟨q, hq, inside, _⟩ := tail.locate (after_head hj v)
        exact apart_inside (sep q hq) (ok.inside u) inside
    · rw [if_neg u]
      by_cases v : j < p.capacity
      · rw [if_pos v]
        obtain ⟨q, hq, inside, _⟩ := tail.locate (after_head hi u)
        exact reverse (apart_inside (sep q hq) (ok.inside v) inside)
      · rw [if_neg v]
        exact ih tail (after_head hi u) (after_head hj v) (by omega)

/-- The actual function that supplies the n coordinates, with all
    obligations of the natural-coordinate packing model. -/
structure Index (W H a b n : ℕ) (f : ℕ → Box) : Prop where
  shape : ∀ i < n, Shape a b (f i).w (f i).h
  fit : ∀ i < n, Within W H (f i)
  apart : ∀ i < n, ∀ j < n, i ≠ j → Apart (f i) (f j)

theorem Layout.index (lay : Layout W H a b ps) (enough : n ≤ total ps) :
    Index W H a b n (readAt ps) := by
  constructor
  · intro i hi
    obtain ⟨_, _, _, shape⟩ := lay.locate (hi.trans_le enough)
    exact shape
  · intro i hi
    obtain ⟨p, hp, inside, _⟩ := lay.locate (hi.trans_le enough)
    have cap := (lay.localFit p hp).fit
    exact ⟨inside.2.2.1.trans cap.1, inside.2.2.2.trans cap.2⟩
  · intro i hi j hj ne
    exact lay.separate (hi.trans_le enough) (hj.trans_le enough) ne

theorem Index.sound {f : ℕ → Box} (data : Index W H a b n f) :
    RealPacks W H a b n := by
  apply real_iff_nat.mpr
  exact ⟨fun i => (f i.val).w, fun i => (f i.val).h, fun i => (f i.val).x,
    fun i => (f i.val).y, fun i => data.shape i i.isLt, fun i => data.fit i i.isLt,
    fun i j h => data.apart i i.isLt j j.isLt (fun e => h (Fin.ext e))⟩

theorem accept_sound (ok : accept W H a b n ps = true) : RealPacks W H a b n := by
  obtain ⟨_, _, lay, enough⟩ := accept_iff.mp ok
  exact (lay.index enough).sound

#print axioms separated_iff
#print axioms accept_iff
#print axioms Layout.locate
#print axioms Layout.separate
#print axioms Layout.index
#print axioms accept_sound

/-! ## Coverage without a compactness claim -/

/-- One tile can always be represented by a grid with one column and one row. -/
def singleton (x y u v : ℕ) : Panel := ⟨x, y, u, v, u, v, 1, 0⟩

private theorem one_grid {x y u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (dir : Shape a b u v) (inside : x+u ≤ W ∧ y+v ≤ H) :
    (singleton x y u v).Legal W H a b ∧ (singleton x y u v).capacity = 1 := by
  have hu : 0 < u := by unfold Shape at dir; omega
  have hv : 0 < v := by unfold Shape at dir; omega
  constructor
  · refine ⟨hu, hv, Nat.zero_lt_one, dir, inside, 1, 1, by decide, by decide, .inl rfl, ?_, ?_⟩
    · simp [singleton, side]
    · simp [singleton, side]
  · simpa only [Panel.capacity, singleton, Nat.sub_self, Nat.sub_zero] using
      Nat.div_self (Nat.mul_pos hu hv)

/-- The converse uses one grid per tile. The resulting list can be
    exponentially long in the length of the binary input. -/
theorem singleton_cover (ha : 0 < a) (hb : 0 < b) (pack : RealPacks W H a b n) :
    ∃ ps : List Panel, ps.length = n ∧ accept W H a b n ps = true := by
  obtain ⟨u, v, x, y, dir, fit, apart⟩ := real_iff_nat.mp pack
  let f := fun i : Fin n => singleton (x i) (y i) (u i) (v i)
  have all (i : Fin n) : (f i).Legal W H a b ∧ (f i).capacity = 1 :=
    one_grid ha hb (dir i) (fit i)
  refine ⟨List.ofFn f, List.length_ofFn, accept_iff.mpr ⟨ha, hb, ⟨?_, ?_⟩, ?_⟩⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (all i).1
  · rw [List.pairwise_ofFn]
    exact fun i j h => apart i j (ne_of_lt h)
  · rw [total, List.map_ofFn, List.sum_ofFn]
    simp [Function.comp_def, fun i => (all i).2]

theorem unrestricted_iff (ha : 0 < a) (hb : 0 < b) :
    (∃ ps, accept W H a b n ps = true) ↔ RealPacks W H a b n :=
  ⟨fun ⟨_, ok⟩ => accept_sound ok, fun h =>
    let ⟨ps, _, ok⟩ := singleton_cover ha hb h
    ⟨ps, ok⟩⟩

#print axioms singleton_cover
#print axioms unrestricted_iff


/-! ## Original input, both orientations of the board and both tile orders -/

structure Record where
  transpose : Bool
  swapSides : Bool
  panels : List Panel
  deriving Repr

variable {A B u v : ℕ} {f : ℕ → Box} {r : Record}

def select (flag : Bool) (x y : ℕ) := if flag then y else x

/-- An explicit unit factor permits using the physical units directly
    (g = 1), any common divisor, or full normalization. -/
def verifyAt (A B u v n g : ℕ) (r : Record) : Bool :=
  decide (0 < A ∧ 0 < B ∧ 0 < u ∧ 0 < v ∧ 0 < n ∧ 0 < g ∧ g ∣ u ∧ g ∣ v) &&
    accept (select r.transpose (A/g) (B/g)) (select r.transpose (B/g) (A/g))
      (select r.swapSides (u/g) (v/g)) (select r.swapSides (v/g) (u/g)) n r.panels

/-- The reference reader uses the greatest common divisor of the tile sides. -/
def verify (A B u v n : ℕ) (r : Record) : Bool := verifyAt A B u v n (u.gcd v) r

/-- Explicit laws of the list, including the original five integers. -/
structure Laws (A B u v n g : ℕ) (r : Record) : Prop where
  positive : 0 < A ∧ 0 < B ∧ 0 < u ∧ 0 < v ∧ 0 < n
  common : 0 < g ∧ g ∣ u ∧ g ∣ v
  layout : Layout (select r.transpose (A/g) (B/g)) (select r.transpose (B/g) (A/g))
      (select r.swapSides (u/g) (v/g)) (select r.swapSides (v/g) (u/g)) r.panels
  capacity : n ≤ total r.panels

theorem verifyAt_iff : verifyAt A B u v n g r = true ↔ Laws A B u v n g r := by
  rw [verifyAt, Bool.and_eq_true, decide_eq_true_eq, accept_iff]
  constructor
  · rintro ⟨⟨hA, hB, hu, hv, hn, h⟩, _, _, lay, enough⟩
    exact ⟨⟨hA, hB, hu, hv, hn⟩, h, lay, enough⟩
  · rintro ⟨⟨hA, hB, hu, hv, hn⟩, ⟨hg, du, dv⟩, lay, enough⟩
    have up := Nat.div_pos (Nat.le_of_dvd hu du) hg
    have vp := Nat.div_pos (Nat.le_of_dvd hv dv) hg
    exact ⟨⟨hA, hB, hu, hv, hn, hg, du, dv⟩,
      by unfold select; split <;> assumption, by unfold select; split <;> assumption,
      lay, enough⟩

theorem verify_iff : verify A B u v n r = true ↔ Laws A B u v n (u.gcd v) r :=
  verifyAt_iff

def axes (flag : Bool) (b : Box) := if flag then Grids.turn b else b

private theorem restoreAxes (t : Bool)
    (h : Index (select t W H) (select t H W) a b n f) :
    Index W H a b n (fun i => axes t (f i)) := by
  cases t with
  | false => exact h
  | true =>
    change Index H W a b n f at h
    constructor
    · intro i hi
      have orient := h.shape i hi
      change Shape a b (f i).h (f i).w
      unfold Shape at *
      omega
    · intro i hi
      exact ⟨(h.fit i hi).2, (h.fit i hi).1⟩
    · intro i hi j hj ne
      rcases h.apart i hi j hj ne with x | x | y | y
      · exact .inr (.inr (.inl x))
      · exact .inr (.inr (.inr x))
      · exact .inl y
      · exact .inr (.inl y)

private theorem restoreSides (t : Bool)
    (h : Index W H (select t a b) (select t b a) n f) :
    Index W H a b n f := by
  cases t with
  | false => exact h
  | true =>
    change Index W H b a n f at h
    exact ⟨fun i hi => (h.shape i hi).symm, h.fit, h.apart⟩

private theorem restoreScale (du : g ∣ u) (dv : g ∣ v)
    (h : Index (A/g) (B/g) (u/g) (v/g) n f) :
    Index A B u v n (fun i => scaled g (f i)) := by
  constructor
  · intro i hi
    rcases h.shape i hi with ⟨w, t⟩ | ⟨w, t⟩
    · exact .inl ⟨by change g*(f i).w = u; rw [w, Nat.mul_div_cancel' du],
        by change g*(f i).h = v; rw [t, Nat.mul_div_cancel' dv]⟩
    · exact .inr ⟨by change g*(f i).w = v; rw [w, Nat.mul_div_cancel' dv],
        by change g*(f i).h = u; rw [t, Nat.mul_div_cancel' du]⟩
  · intro i hi
    have fit := h.fit i hi
    simp only [Within, scaled, ← Nat.mul_add]
    exact ⟨(Nat.mul_le_mul_left g fit.1).trans (Nat.mul_div_le A g),
      (Nat.mul_le_mul_left g fit.2).trans (Nat.mul_div_le B g)⟩
  · intro i hi j hj ne
    simp only [Apart, scaled, ← Nat.mul_add]
    exact (h.apart i hi j hj ne).imp (Nat.mul_le_mul_left g)
      (Or.imp (Nat.mul_le_mul_left g) (Or.imp (Nat.mul_le_mul_left g) (Nat.mul_le_mul_left g)))

/-- One physical tile in the original units. Requires a verified record
    and an index strictly below its requested count. -/
def originalTile (g : ℕ) (r : Record) (i : ℕ) :=
  scaled g (axes r.transpose (readAt r.panels i))

theorem checked_index (ok : verifyAt A B u v n g r = true) :
    Index A B u v n (originalTile g r) := by
  obtain ⟨_, ⟨_, du, dv⟩, lay, enough⟩ := verifyAt_iff.mp ok
  exact restoreScale du dv (restoreSides r.swapSides
    (restoreAxes r.transpose (lay.index enough)))

theorem verifyAt_sound (ok : verifyAt A B u v n g r = true) : RealPacks A B u v n :=
  (checked_index ok).sound

theorem verify_sound (ok : verify A B u v n r = true) : RealPacks A B u v n :=
  verifyAt_sound ok

/-- This guarded interface performs verification before calculating a tile. -/
def read (A B u v n : ℕ) (r : Record) (i : ℕ) : Option Box :=
  if verify A B u v n r && decide (i < n) then some (originalTile (u.gcd v) r i) else none

theorem read_iff {t : Box} : read A B u v n r i = some t ↔
    verify A B u v n r = true ∧ i < n ∧ originalTile (u.gcd v) r i = t := by
  simp [read, and_assoc]

theorem read_valid {t : Box} (ok : read A B u v n r i = some t) :
    Shape u v t.w t.h ∧ Within A B t := by
  obtain ⟨verified, hi, rfl⟩ := read_iff.mp ok
  have fit := checked_index (g := u.gcd v) verified
  exact ⟨fit.shape i hi, fit.fit i hi⟩

theorem read_separate {t z : Box} (hi : read A B u v n r i = some t)
    (hj : read A B u v n r j = some z) (ne : i ≠ j) : Apart t z := by
  obtain ⟨verified, lt, rfl⟩ := read_iff.mp hi
  obtain ⟨_, lt', rfl⟩ := read_iff.mp hj
  exact (checked_index (g := u.gcd v) verified).apart i lt j lt' ne

/-- Exact coverage with no bound on the number of panels. Completeness
    needs only the two false flags and one singleton grid per tile. -/
theorem original_iff (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) :
    (∃ r, verify A B u v n r = true) ↔ RealPacks A B u v n := by
  constructor
  · exact fun ⟨_, ok⟩ => verify_sound ok
  · intro fit
    have hg := Nat.gcd_pos_of_pos_left v hu
    have du := Nat.gcd_dvd_left u v
    have dv := Nat.gcd_dvd_right u v
    obtain ⟨ps, _, ok⟩ := singleton_cover (Nat.div_pos (Nat.le_of_dvd hu du) hg)
      (Nat.div_pos (Nat.le_of_dvd hv dv) hg) ((normalize_gcd hu).mp fit)
    obtain ⟨_, _, lay, enough⟩ := accept_iff.mp ok
    exact ⟨⟨false, false, ps⟩, verify_iff.mpr ⟨⟨hA, hB, hu, hv, hn⟩, ⟨hg, du, dv⟩,
      lay, enough⟩⟩

#print axioms verifyAt_iff
#print axioms verify_iff
#print axioms checked_index
#print axioms verifyAt_sound
#print axioms verify_sound
#print axioms read_iff
#print axioms read_valid
#print axioms read_separate
#print axioms original_iff


/-! ## Prefixes and exact bounds for small remainder -/

/-- Read a shorter nonempty prefix of the same certificate. -/
theorem prefix_ok {k : ℕ} (ok : verify A B u v n r = true) (hk : 0 < k) (kn : k ≤ n) :
    verify A B u v k r = true := by
  obtain ⟨⟨hA,hB,hu,hv,_⟩,common,lay,cap⟩ := verify_iff.mp ok
  exact verify_iff.mpr ⟨⟨hA,hB,hu,hv,hk⟩,common,lay,kn.trans cap⟩

/-- A full verified list gives the optimum whenever its total is the
    floor-area bound on the normalized board. The upper bound applies
    to arbitrary packings, with arbitrary real positions. -/
theorem exact_of_area (ok : verify A B u v n r = true)
    (small : (A/(u.gcd v)) * (B/(u.gcd v)) <
      (total r.panels + 1) * ((u/(u.gcd v)) * (v/(u.gcd v)))) (k : ℕ) :
    RealPacks A B u v k ↔ k ≤ total r.panels := by
  obtain ⟨_, _, hu, _, _⟩ := (verify_iff.mp ok).positive
  constructor
  · intro fit
    have bound := Central.area_le ((normalize_gcd hu).mp fit)
    by_contra bad
    have big := Nat.mul_le_mul_right ((u/(u.gcd v)) * (v/(u.gcd v)))
      (show total r.panels + 1 ≤ k by omega)
    omega
  · intro want
    obtain ⟨pos, common, lay, _⟩ := verify_iff.mp ok
    have h := lay.index want
    exact (restoreScale common.2.1 common.2.2
      (restoreSides r.swapSides (restoreAxes r.transpose h))).sound

/-- The first example of the packet manuscript. -/
def five : Record := ⟨false, false, [⟨0, 0, 136, 139, 7, 9, 5, 1⟩]⟩

theorem five_ok : verify 136 139 9 7 300 five = true := by rfl

theorem five_exact (k : ℕ) : RealPacks 136 139 9 7 k ↔ k ≤ 300 :=
  exact_of_area five_ok (by decide) k

example : verify 136 139 9 7 301 five = false := by rfl
example : verify 136 139 9 7 300 { five with panels := five.panels ++ five.panels } =
    false := by rfl
example : verify 136 139 9 7 300 ⟨false, false, [⟨0,0,136,139,7,9,5,-1⟩]⟩ =
    false := by rfl
example : verify 136 139 9 7 300 ⟨false, false, [⟨0,0,136,138,7,9,5,1⟩]⟩ =
    false := by rfl
example : verify 136 139 9 7 300 ⟨false, false, [⟨0,0,136,139,7,9,0,1⟩]⟩ =
    false := by rfl
example : read 136 139 9 7 299 five 299 = none := by rfl
example : read 136 139 9 7 300 five 299 = some ⟨129,130,7,9⟩ := by rfl
example : read 279 273 14 18 300 { five with transpose := true, swapSides := true } 299 =
    some ⟨260,258,18,14⟩ := by rfl

/-- The 681 by 688 example after the first cycle transfer of the reference
    audit. Adjacent equal-orientation free grids were merged into rectangles.
    The two 103 by 103 packets keep their original records. -/
def mixed : Record := ⟨false, false, [
  ⟨408, 0, 52, 51, 13, 17, 1, 1⟩,
  ⟨306, 52, 103, 103, 13, 17, 2, 1⟩,
  ⟨255, 156, 52, 51, 13, 17, 1, 1⟩,
  ⟨204, 208, 52, 51, 13, 17, 1, 1⟩,
  ⟨153, 260, 52, 51, 13, 17, 1, 1⟩,
  ⟨51, 312, 103, 103, 13, 17, 2, 1⟩,
  ⟨0, 416, 52, 51, 13, 17, 1, 1⟩,
  ⟨0, 312, 51, 104, 17, 13, 1, 0⟩,
  ⟨52, 415, 102, 52, 17, 13, 1, 0⟩,
  ⟨460, 208, 221, 51, 13, 17, 1, 0⟩,
  ⟨204, 467, 52, 221, 13, 17, 1, 0⟩,
  ⟨0, 260, 153, 52, 17, 13, 1, 0⟩,
  ⟨460, 259, 221, 52, 17, 13, 1, 0⟩,
  ⟨154, 311, 51, 156, 17, 13, 1, 0⟩,
  ⟨409, 311, 221, 104, 17, 13, 1, 0⟩,
  ⟨307, 415, 153, 52, 17, 13, 1, 0⟩,
  ⟨409, 51, 51, 260, 17, 13, 1, 0⟩,
  ⟨0, 156, 255, 52, 17, 13, 1, 0⟩,
  ⟨307, 155, 102, 260, 17, 13, 1, 0⟩,
  ⟨0, 208, 204, 52, 17, 13, 1, 0⟩,
  ⟨256, 207, 51, 260, 17, 13, 1, 0⟩,
  ⟨205, 259, 51, 208, 17, 13, 1, 0⟩,
  ⟨630, 311, 51, 377, 17, 13, 1, 0⟩,
  ⟨460, 415, 170, 273, 17, 13, 1, 0⟩,
  ⟨0, 0, 408, 52, 17, 13, 1, 0⟩,
  ⟨460, 0, 221, 208, 17, 13, 1, 0⟩,
  ⟨0, 52, 306, 104, 17, 13, 1, 0⟩,
  ⟨0, 467, 204, 221, 17, 13, 1, 0⟩,
  ⟨256, 467, 204, 221, 17, 13, 1, 0⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem mixed_ok : verify 681 688 17 13 2120 mixed = true := by rfl

theorem mixed_exact (k : ℕ) : RealPacks 681 688 17 13 k ↔ k ≤ 2120 :=
  exact_of_area mixed_ok (by decide) k

#print axioms prefix_ok
#print axioms exact_of_area
#print axioms five_ok
#print axioms five_exact
#print axioms mixed_ok
#print axioms mixed_exact

end PalletLoading.PacketUnion

