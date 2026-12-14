import Std

/-!
The four-side order model at any positive height. The two Boolean
fields store the direction along each unit edge. The MV encoding of
a direction b at an upper or left endpoint (r,c) is (even (r+c) == b).
Only values at internal edges are used.
-/

namespace ThreeRows.Rectangles

structure Point where
  row : Nat
  col : Nat
  deriving DecidableEq

structure Sheet where
  height : Nat
  width : Nat
  east : Nat → Nat → Bool
  south : Nat → Nat → Bool

def Inside (m : Sheet) (x : Point) := x.row < m.height ∧ x.col < m.width

def early (a b : Point) (fwd : Bool) : Point := if fwd then a else b
def late (a b : Point) (fwd : Bool) : Point := if fwd then b else a

inductive Edge (m : Sheet) : Point → Point → Nat → Prop
  | across {r c} (hr : r < m.height) (hc : c+1 < m.width) :
    Edge m (early ⟨r,c⟩ ⟨r,c+1⟩ (m.east r c)) (late ⟨r,c⟩ ⟨r,c+1⟩ (m.east r c)) (c%2)
  | down {r c} (hr : r+1 < m.height) (hc : c < m.width) :
    Edge m (early ⟨r,c⟩ ⟨r+1,c⟩ (m.south r c)) (late ⟨r,c⟩ ⟨r+1,c⟩ (m.south r c)) (2+r%2)

abbrev Layers := Point → Nat

structure Valid (m : Sheet) (w : Layers) : Prop where
  unique : ∀ x y, Inside m x → Inside m y → w x = w y → x = y
  rises : ∀ x y p, Edge m x y p → w x < w y
  pages : ∀ x y u v p, Edge m x y p → Edge m u v p →
    ¬ (w x < w u ∧ w u < w y ∧ w y < w v)

def Foldable (m : Sheet) := ∃ w, Valid m w

variable {m : Sheet} {w : Layers} {x y u v : Point} {p : Nat}

theorem inside_edge (h : Edge m x y p) : Inside m x ∧ Inside m y := by
  cases h with
  | @across r c hr hc =>
    cases m.east r c <;> simp [Inside,early,late] <;> omega
  | @down r c hr hc =>
    cases m.south r c <;> simp [Inside,early,late] <;> omega

def mate (x : Point) (p : Nat) :=
  if p < 2 then
    Point.mk x.row (if x.col%2 = p then x.col+1 else x.col-1)
  else Point.mk (if 2+x.row%2 = p then x.row+1 else x.row-1) x.col

theorem partners (h : Edge m x y p) : mate x p = y ∧ mate y p = x := by
  cases h with
  | @across r c hr hc =>
    have lt : c%2 < 2 := by omega
    have ne : (c+1)%2 ≠ c%2 := by omega
    cases m.east r c <;> simp [early,late,mate,lt,ne]
  | @down r c hr hc =>
    have lt : ¬ 2+r%2 < 2 := by omega
    have ne : (r+1)%2 ≠ r%2 := by omega
    cases m.south r c <;> simp [early,late,mate,lt,ne]

/-- Under two nondecreasing interval comparisons and an interleaving
of the middle endpoints, noncrossing forces equality of the edges. -/
theorem same_interval (ok : Valid m w) (a : Edge m x y p) (b : Edge m u v p)
    (lo : w x ≤ w u) (mid : w u ≤ w y) (hi : w y ≤ w v) :
    x = u ∧ y = v := by
  obtain ⟨ix,iy⟩ := inside_edge a
  obtain ⟨iu,iv⟩ := inside_edge b
  have ends := partners a
  have more := partners b
  have ab := ok.rises _ _ _ a
  have cd := ok.rises _ _ _ b
  have no := ok.pages _ _ _ _ _ a b
  have eq : w x = w u ∨ w u = w y ∨ w y = w v := by omega
  rcases eq with e|e|e
  · obtain rfl := ok.unique _ _ ix iu e
    exact ⟨rfl,ends.1.symm.trans more.1⟩
  · obtain rfl := ok.unique _ _ iu iy e
    have ex := ends.2.symm.trans more.1
    rw [ex] at ab
    omega
  · obtain rfl := ok.unique _ _ iy iv e
    exact ⟨ends.2.symm.trans more.2,rfl⟩

/-- Duplicate the last row. In each column choose the direction into
the new row by the parity of the column. -/
def extra (m : Sheet) : Sheet :=
  ⟨m.height+1,m.width,
   fun r c => if r = m.height then m.east (m.height-1) c else m.east r c,
   fun r c => if r+1 = m.height then c%2 == 0 else m.south r c⟩

def collapse (m : Sheet) (x : Point) :=
  if x.row = m.height then Point.mk (m.height-1) x.col else x

def offset (m : Sheet) (x : Point) : Nat :=
  if x.row = m.height then 1-x.col%2 else if x.row+1 = m.height then x.col%2 else 0

def expand (m : Sheet) (w : Layers) (x : Point) :=
  2*w (collapse m x) + offset m x

theorem retained (e : Edge m x y p) : Edge (extra m) x y p := by
  cases e with
  | @across r c hr hc =>
    have h := Edge.across (m := extra m) (r := r) (c := c) (by change r < m.height+1; omega) hc
    simpa only [extra,if_neg (show r ≠ m.height by omega)] using h
  | @down r c hr hc =>
    have h := Edge.down (m := extra m) (r := r) (c := c) (by change r+1 < m.height+1; omega) hc
    simpa only [extra,if_neg (show r+1 ≠ m.height by omega)] using h

theorem coarsen (h : Foldable (extra m)) : Foldable m := by
  obtain ⟨w,ok⟩ := h
  have inc (z) (hz : Inside m z) : Inside (extra m) z := ⟨Nat.lt_succ_of_lt hz.1,hz.2⟩
  exact ⟨w,fun x y hx hy => ok.unique _ _ (inc x hx) (inc y hy),
    fun _ _ _ a => ok.rises _ _ _ (retained a),
    fun _ _ _ _ _ a b => ok.pages _ _ _ _ _ (retained a) (retained b)⟩

theorem bit (m : Sheet) (x : Point) : offset m x ≤ 1 := by
  unfold offset; split <;> first | omega | (split <;> omega)

theorem order (a : expand m w x < expand m w y) : w (collapse m x) ≤ w (collapse m y) := by
  have := bit m y
  unfold expand at a
  omega

theorem not_both (h : Edge (extra m) x y p) : offset m x + offset m y ≤ 1 := by
  cases h with
  | @across r c hr hc =>
    cases (extra m).east r c <;> simp only [early,late,if_true,Bool.false_eq_true,if_false,offset]
    all_goals repeat' first | split | omega
  | @down r c hr hc =>
    change r+1 < m.height+1 at hr
    cases (extra m).south r c <;> simp only [early,late,if_true,Bool.false_eq_true,if_false,offset]
    all_goals repeat' first | split | omega

theorem projected (hm : 0 < m.height) (h : Edge (extra m) x y p) (w : Layers) :
    Edge m (collapse m x) (collapse m y) p ∨ expand m w x + 1 = expand m w y := by
  cases h with
  | @across r c hr hc =>
    change r < m.height+1 at hr
    by_cases e : r = m.height
    · subst r
      left
      have a := Edge.across (m := m) (r := m.height-1) (by omega) (c := c) hc
      simp only [extra,if_true,early,late,collapse]
      split <;> simp_all [early,late]
    · left
      have a := Edge.across (m := m) (r := r) (by omega) (c := c) hc
      simp only [extra,if_neg e,early,late,collapse]
      split <;> simp_all [early,late]
  | @down r c hr hc =>
    change r+1 < m.height+1 at hr
    by_cases e : r+1 = m.height
    · right
      have par : c%2 = 0 ∨ c%2 = 1 := by omega
      rcases par with z|z <;> simp [extra,early,late,expand,collapse,offset,z,← e] <;> omega
    · left
      have ne : r ≠ m.height := by omega
      have a := Edge.down (m := m) (r := r) (by omega) (c := c) hc
      simp only [extra,if_neg e,early,late,collapse]
      split <;> simp_all [early,late]

theorem expand_inj (hm : 0 < m.height) (ok : Valid m w)
    (hx : Inside (extra m) x) (hy : Inside (extra m) y)
    (eq : expand m w x = expand m w y) : x = y := by
  have im (z) (hz : Inside (extra m) z) : Inside m (collapse m z) := by
    simp only [Inside,extra] at hz
    unfold collapse
    split <;> simp only [Inside] <;> omega
  have a := bit m x
  have b := bit m y
  unfold expand at eq
  have h := ok.unique _ _ (im x hx) (im y hy) (by omega)
  have d : offset m x = offset m y := by omega
  cases x; cases y
  simp only [Inside,extra] at hx hy
  simp only [collapse] at h
  simp only [offset] at d
  simp only [Point.mk.injEq]
  split at h <;> split at h <;> simp only [Point.mk.injEq] at h
  all_goals repeat' first | split at d | omega

theorem refine_order (hm : 0 < m.height) (ok : Valid m w) : Valid (extra m) (expand m w) := by
  constructor
  · exact fun _ _ => expand_inj hm ok
  · intro x y p h
    rcases projected hm h w with a|a
    · have := ok.rises _ _ _ a
      have b := bit m x
      unfold expand; omega
    · omega
  · intro x y u v p h g bad
    obtain ⟨l,c,t⟩ := bad
    rcases projected hm h w with a|a
    · rcases projected hm g w with b|b
      · obtain ⟨s,e⟩ := same_interval ok a b (order l) (order c) (order t)
        have d := not_both g
        unfold expand at l t
        rw [s] at l
        rw [e] at t
        omega
      · omega
    · omega

theorem add_row (hm : 0 < m.height) : Foldable m ↔ Foldable (extra m) := by
  constructor
  · rintro ⟨w,ok⟩
    exact ⟨_,refine_order hm ok⟩
  · exact coarsen

def repeatRows (m : Sheet) : Nat → Sheet
  | 0 => m
  | i+1 => extra (repeatRows m i)

theorem dimensions (m : Sheet) (i : Nat) :
    (repeatRows m i).height = m.height+i ∧ (repeatRows m i).width = m.width := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih => simp [repeatRows,extra,ih.1,ih.2,Nat.add_assoc]

theorem extend_iff (m : Sheet) (hm : 0 < m.height) (i : Nat) :
    Foldable m ↔ Foldable (repeatRows m i) := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    exact ih.trans (add_row (by rw [(dimensions m i).1]; omega))

end ThreeRows.Rectangles
