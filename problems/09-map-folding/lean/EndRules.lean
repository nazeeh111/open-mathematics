import TimedRegion

/-! Interpretation of the interval rules at an end of the interval. -/
namespace Morgan.Sweep
open Disk

def riseOf (k : Nat) : Int := if k = 2 then 1 else if k = 3 then -1 else 0

structure Turns (o : Outline) : Prop where
  step : ∀ {i}, i < o.size → o.level (i+1) = o.level i + riseOf (o.atom i)
  turn : ∀ {i}, i < o.size → o.pos (i+1) = if o.atom i < 2 then o.pos i else !o.pos i
  high : o.col 0 = 0
  low : o.col 1 = 0
  neg : o.pos 1 = false

structure Span (o : Outline) (i j : Nat) : Prop where
  lt : i < j
  mx : j ≤ o.size
  odd : o.pos i ≠ o.pos j

def port (i j : Nat) (s : Int) : Port := ⟨⟨i,j⟩,s⟩
def Accept (o : Outline) (i j : Nat) (s : Int) := ∃ A, Ready o (port i j s) A

variable {o : Outline} {i j k : Nat} {s t : Int}

theorem Accept.shape (p : Accept o i j s) : Span o i j := by
  obtain ⟨_,b⟩ := p
  exact ⟨b.good.lt,b.good.bound,b.good.opp⟩

theorem Accept.level (p : Accept o i j s) : o.level j = o.level i + 1 := by
  obtain ⟨_,b⟩ := p
  exact b.good.rise

theorem quiet (T : Turns o) (k : i < o.size) (h : o.atom i < 2) :
    o.level (i+1) = o.level i ∧ o.pos (i+1) = o.pos i := by
  have e := T.step k
  simp [riseOf,Nat.ne_of_lt h,show o.atom i ≠ 3 by omega] at e
  exact ⟨e,by rw [T.turn k,if_pos h]⟩

theorem reflex (T : Turns o) (k : i < o.size) (h : o.atom i = 3) :
    o.level (i+1) = o.level i + -1 ∧ o.pos (i+1) = !o.pos i := by
  rw [T.step k,T.turn k,h]
  simp [riseOf]

theorem guard_pos (q : Span o i j) (p : o.pos i = true) : o.pos j = false := by
  have n := q.odd
  cases h : o.pos j <;> simp_all

theorem guard_neg (q : Span o i j) (p : o.pos i = false) : o.pos j = true := by
  have n := q.odd
  cases h : o.pos j <;> simp_all

theorem bud_rule (T : Turns o) (q : Span o i (i+1)) (h : o.atom i = 2)
    (z : i = 1 ∨ s = 0) : Accept o i (i+1) s := by
  have g : Good o ⟨i,i+1⟩ := ⟨q.lt,q.mx,q.odd,by
    dsimp
    rw [T.step (Nat.lt_of_lt_of_le q.lt q.mx),h]
    rfl⟩
  refine ⟨_,bud (r := port i (i+1) s) g rfl
    (if o.pos i then .cap false (o.col i) (o.col (i+1))
     else .cap true (o.col (i+1)) (o.col i)) ?_⟩
  intro p v
  cases e : o.pos i <;> rcases z with rfl|rfl <;>
    simp [cost,Tile.ports,Tile.marks,letter,read,face,Port.use,Port.g,bound,port,e,h,T.low]

theorem skip_pos (T : Turns o) (q : Span o i (j+1)) (e : o.pos i = true)
    (h : o.atom j < 2) (k : i = 0 ∨ t = s - sign (o.atom j))
    (child : Accept o i j t) : Accept o i (j+1) s := by
  have cj := child.shape
  have f := guard_pos cj e
  have g : Good o ⟨i,j+1⟩ := ⟨q.lt,q.mx,q.odd,by
    dsimp; rw [(quiet T q.mx h).1,child.level]⟩
  obtain ⟨A,a⟩ := child
  refine ⟨_,oneChild (r := port i (j+1) s) g a ⟨by exact Nat.le_refl _,Nat.le_succ _⟩
    (Nat.le_succ _) (Nat.le_refl _) (.inr (Nat.lt_succ_self _))
    (.skip (sign (o.atom j)) (o.col i) (o.col (j+1)) (o.col j) (-s)) ?_⟩
  intro p v
  have c2 : o.atom j ≠ 2 := Nat.ne_of_lt h
  have c3 : o.atom j ≠ 3 := by omega
  have eq : gap (o.col i) (o.col j) (-t) = gap (o.col i) (o.col j) (-s + sign (o.atom j)) := by
    rcases k with rfl|h'
    · simp [T.high]
    rw [show -t = -s + sign (o.atom j) by omega]
  simp [cost,Tile.ports,Tile.marks,letter,read,face,back,Port.use,Port.g,bound,port,
    halves,e,f,c2,c3,eq]

theorem skip_neg (T : Turns o) (q : Span o i j) (e : o.pos i = false)
    (h : o.atom i < 2) (child : Accept o (i+1) j (s - sign (o.atom i))) :
    Accept o i j s := by
  have qi := quiet T (Nat.lt_of_lt_of_le q.lt q.mx) h
  have g : Good o ⟨i,j⟩ := ⟨q.lt,q.mx,q.odd,by dsimp; rw [child.level,qi.1]⟩
  obtain ⟨A,a⟩ := child
  refine ⟨_,oneChild (r := port i j s) g a ⟨Nat.le_succ _,Nat.le_refl _⟩
    (Nat.le_refl _) (Nat.le_succ _) (.inl (Nat.lt_succ_self _))
    (.skip (sign (o.atom i)) (o.col j) (o.col (i+1)) (o.col i) (s - sign (o.atom i))) ?_⟩
  intro p v
  have c2 : o.atom i ≠ 2 := Nat.ne_of_lt h
  have c3 : o.atom i ≠ 3 := by omega
  simp [cost,Tile.ports,Tile.marks,letter,read,face,back,Port.use,Port.g,bound,port,
    halves,e,qi.2,c2,c3]
  omega

theorem match_rule (T : Turns o) (q : Span o i (j+1))
    (hi : o.atom i < 2) (same : o.atom j = o.atom i)
    (z : i = 1 ∨ s = 0) (child : Accept o (i+1) j 0) : Accept o i (j+1) s := by
  have left := quiet T (Nat.lt_of_lt_of_le q.lt q.mx) hi
  have hj : o.atom j < 2 := by omega
  have right := quiet T q.mx hj
  have g : Good o ⟨i,j+1⟩ := ⟨q.lt,q.mx,q.odd,by
    dsimp; rw [right.1,child.level,left.1]⟩
  have c2 : o.atom i ≠ 2 := Nat.ne_of_lt hi
  have c3 : o.atom i ≠ 3 := by omega
  have cj := child.shape
  obtain ⟨A,a⟩ := child
  refine ⟨_,oneChild (r := port i (j+1) s) g a ⟨Nat.le_succ _,Nat.le_succ _⟩
    (Nat.le_refl _) (Nat.le_refl _) (.inl (Nat.lt_succ_self _))
    (if o.pos i then
      .through (sign (o.atom i)) (o.col i) (o.col (i+1)) (o.col (j+1)) (o.col j)
     else .through (sign (o.atom i)) (o.col j) (o.col (j+1)) (o.col (i+1)) (o.col i)) ?_⟩
  intro p v
  cases e : o.pos i
  · have f := guard_neg cj (left.2.trans e)
    rcases z with rfl|rfl <;>
      simp [cost,Tile.ports,Tile.marks,letter,read,face,back,Port.use,Port.g,bound,port,
        halves,left.2,e,f,same,c2,c3,T.low] <;> omega
  · have f := guard_pos cj (left.2.trans e)
    have nv : i ≠ 1 := fun a => by rw [a,T.neg] at e; contradiction
    rw [z.resolve_left nv]
    simp [cost,Tile.ports,Tile.marks,letter,read,face,back,Port.use,Port.g,bound,port,
      halves,left.2,e,f,same,c2,c3]

theorem free_rule (T : Turns o) (q : Span o 1 (j+1))
    (h : o.atom j < 2) (child : Accept o 1 j 0) : Accept o 1 (j+1) s := by
  have f := guard_neg child.shape T.neg
  have g : Good o ⟨1,j+1⟩ := ⟨q.lt,q.mx,q.odd,by
    dsimp; rw [(quiet T q.mx h).1,child.level]⟩
  obtain ⟨A,a⟩ := child
  refine ⟨_,oneChild (r := port 1 (j+1) s) g a ⟨Nat.le_refl _,Nat.le_succ _⟩
    (Nat.le_succ _) (Nat.le_refl _) (.inr (Nat.lt_succ_self _))
    (.finish (sign (o.atom j)) (o.col j) (o.col (j+1))) ?_⟩
  intro p v
  have c2 : o.atom j ≠ 2 := Nat.ne_of_lt h
  have c3 : o.atom j ≠ 3 := by omega
  simp [cost,Tile.ports,Tile.marks,letter,read,face,back,Port.use,Port.g,bound,port,
    halves,T.low,T.neg,f,c2,c3]
  omega

end Morgan.Sweep
