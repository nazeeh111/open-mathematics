import PhysicalPair
import RankDirection

namespace Morgan.Comb
open Stack Sweep Arches ThreeRows.Rectangles

structure Agrees (m : Sheet) (v : Strip) : Prop where
  rows : m.height = 2
  cols : m.width = v.n
  nonempty : 0 < v.n
  same : ∀ c, c+1 < v.n → m.south 0 (c+1) =
    if v.dir c = v.dir (c+1) then !m.south 0 c else m.south 0 c
  top : ∀ c, c+1 < v.n → v.hit c = (m.east 0 c == m.south 0 c)
  bottom : ∀ c, c+1 < v.n →
    m.east 1 c = lowerDir (v.dir c) (v.dir (c+1)) (m.east 0 c)

def drawing (w : Ranks) : Layers := fun x => layer (w (x.col+1)) x.row
def parity (v : Strip) (w : Ranks) (c : Nat) := axis (v.dir c) (w (c+1))
def needsFlip (m : Sheet) (w : Ranks) (i : Nat) := ((w (i+1)).page == m.south 0 i)

variable {P : Pages} {w : Ranks} {v : Strip} {m : Sheet} {i j k : Nat}

theorem compare (h : Done (script v) w P) (lt : i+1 < v.n) :
    PairedWalls P (v.dir i) (v.dir (i+1)) (v.hit i) (w (i+1)) (w (i+2)) :=
  local_shape i (h.clean.ok (present (Nat.zero_lt_succ _) (Nat.le_of_lt lt)))
    (h.clean.ok (present (Nat.zero_lt_succ _) lt)) (h.placed (forLocal lt))

theorem parity_formula (h : Done (script v) w P) (lt : i < v.n) :
    parity v w i = if i%2 = 0 then parity v w 0 else !parity v w 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have eq : parity v w (i+1) = !parity v w i := (compare h lt).sameSide
    rw [eq,ih (Nat.lt_trans (Nat.lt_succ_self _) lt)]
    by_cases e : i%2 = 0
    · rw [if_pos e,if_neg (by omega)]
    rw [if_neg e,if_pos (by omega),Bool.not_not]

theorem flip_const (g : Agrees m v) (h : Done (script v) w P) (lt : i < v.n) :
    needsFlip m w i = needsFlip m w 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (Nat.lt_trans (Nat.lt_succ_self _) lt)]
    unfold needsFlip
    rw [(compare h lt).phase,g.same i lt]
    by_cases b : v.dir i = v.dir (i+1)
    · rw [if_pos b,if_pos b]; cases (w (i+1)).page <;> cases m.south 0 i <;> rfl
    rw [if_neg b,if_neg b]

theorem layer_ok {u : Wall} (_ok : u.ok) (r : Nat) :
    layer u r = u.lo ∨ layer u r = u.hi := by
  unfold layer
  cases u.page <;> by_cases t : r = 0 <;> simp [t]

theorem layer_distinct {u : Wall} (ok : u.ok) {r t : Nat} (a : r < 2) (b : t < 2)
    (e : layer u r = layer u t) : r = t := by
  unfold Wall.ok at ok
  unfold layer at e
  cases z : u.page <;> simp only [z,Bool.false_eq_true,if_true,if_false] at e <;>
    (repeat' split at e) <;> omega

theorem separated {u t : Wall} (a : u.ok) (b : t.ok) (e : Distinct u t) (r s : Nat) :
    layer u r ≠ layer t s := by
  have := layer_ok a r
  have := layer_ok b s
  unfold Distinct Wall.wrap Wall.before at e
  unfold Wall.ok at a b
  omega

theorem same_rank (g : Agrees m v) (h : Done (script v) w P) {a b}
    (ua : Inside m a) (ub : Inside m b) (e : drawing w a = drawing w b) : a = b := by
  have p := ua.2; have q := ub.2
  rw [g.cols] at p q
  have ha := h.clean.ok (present (i := a.col+1) (by omega) p)
  have hb := h.clean.ok (present (i := b.col+1) (by omega) q)
  by_cases k : a.col+1 = b.col+1
  · have i := ua.1; have j := ub.1
    rw [g.rows] at i j
    unfold drawing at e
    rw [k] at e
    have t := layer_distinct hb i j e
    cases a; cases b; rw [Point.mk.injEq]
    exact ⟨t,Nat.succ.inj k⟩
  exact False.elim (separated ha hb (h.clean.distinct (present (by omega) p)
    (present (by omega) q) k) _ _ e)

theorem vert {u : Wall} (h : u.ok) (x : Bool) :
    if u.page == x then less (layer u 1) (layer u 0) x
    else less (layer u 0) (layer u 1) x := by
  cases e : u.page <;> cases x <;> simp [less,layer,e] <;> exact h

theorem across_point (p q hit ideal bias east : Bool) (r : Nat)
    (aligned : hit = (east == ideal)) (u v : Nat)
    (order : less u v (rowDir p q hit bias r)) :
    let d := if r = 0 then east else lowerDir p q east
    if bias == ideal then less v u d else less u v d := by
  dsimp only
  have result (x z : Bool) (order : less u v x) (hx : x = (if bias == ideal then !z else z)) :
      if bias == ideal then less v u z else less u v z := by
    rw [hx] at order
    cases e : (bias == ideal) <;> cases z <;> simp [less,e] at * <;> assumption
  apply result _ _ order
  rw [aligned]
  cases ideal <;> cases bias <;> cases east <;> by_cases d : p = q <;>
    simp [rowDir,firstRow,lowerDir,d] <;> (repeat' split) <;> rfl

theorem direct (g : Agrees m v) (h : Done (script v) w P)
    {a b p} (ab : Edge m a b p) :
    if needsFlip m w 0 then drawing w b < drawing w a else drawing w a < drawing w b := by
  cases ab with
  | @down r i hr hi =>
    rw [g.rows] at hr
    rw [g.cols] at hi
    have t : r = 0 := by omega
    subst r
    rw [← flip_const g h hi]
    have ok := h.clean.ok (present (i := i+1) (by omega) hi)
    have goal := vert ok (m.south 0 i)
    cases z : m.south 0 i <;> simp only [z,needsFlip,drawing,early,late,less,
      if_true,if_false,Bool.false_eq_true] at goal ⊢ <;> exact goal
  | @across r i hr hi =>
    rw [g.rows] at hr
    rw [g.cols] at hi
    rw [← flip_const g h (Nat.lt_trans (Nat.lt_succ_self _) hi)]
    have t := across_point _ _ _ _ _ _ r (g.top _ hi) _ _ ((compare h hi).direction r)
    have ar : (if r = 0 then m.east 0 i else lowerDir (v.dir i) (v.dir (i+1)) (m.east 0 i)) =
        m.east r i := by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
      · rfl
      exact (g.bottom i hi).symm
    dsimp only at t
    rw [ar] at t
    cases z : m.east r i <;> simp only [z,needsFlip,drawing,early,late,less,
      if_true,if_false,Bool.false_eq_true] at t ⊢ <;> exact t

end Morgan.Comb
