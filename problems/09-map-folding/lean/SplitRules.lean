import EndRules

namespace Morgan.Sweep
open Disk

variable {o : Outline} {i j k : Nat} {s t : Int}

theorem divide_pos (T : Turns o) (q : Span o i j) (e : o.pos i = true)
    (h : o.atom k = 3) (a : Accept o i k s) (b : Accept o (k+1) j 0) :
    Accept o i j s := by
  have f := guard_pos a.shape e
  have u := reflex T (Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) b.shape.lt) q.mx) h
  have g : Good o ⟨i,j⟩ := ⟨q.lt,q.mx,q.odd,by
    dsimp; rw [b.level,u.1,a.level]; omega⟩
  obtain ⟨A,l⟩ := a
  obtain ⟨B,r⟩ := b
  refine ⟨_,twoChildren (r := port i j s) g l r k (.middle rfl rfl rfl rfl)
    (.fork true (o.col k) (o.col (k+1)) (o.col i) (o.col j) (-s)) ?_⟩
  intro p v
  simp [cost,Tile.ports,Tile.marks,letter,read,face,back,Port.use,Port.g,bound,port,
    e,h,u.2,f]
  omega

theorem divide_neg (T : Turns o) (q : Span o i j) (e : o.pos i = false)
    (h : o.atom k = 3) (free : i = 1 ∨ s = t) (a : Accept o i k 0)
    (b : Accept o (k+1) j t) : Accept o i j s := by
  have f := guard_neg a.shape e
  have u := reflex T (Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) b.shape.lt) q.mx) h
  have g : Good o ⟨i,j⟩ := ⟨q.lt,q.mx,q.odd,by
    dsimp; rw [b.level,u.1,a.level]; omega⟩
  obtain ⟨A,l⟩ := a
  obtain ⟨B,r⟩ := b
  refine ⟨_,twoChildren (r := port i j s) g l r k (.middle rfl rfl rfl rfl)
    (.fork false (o.col (k+1)) (o.col k) (o.col j) (o.col i) t) ?_⟩
  intro p v
  rcases free with rfl|rfl <;> simp [cost,Tile.ports,Tile.marks,letter,read,face,back,
    Port.use,Port.g,bound,port,e,h,u.2,f,T.low] <;> omega

theorem top_pos (T : Turns o) (q : Span o i j) (e : o.pos i = true)
    (h : o.atom i = 3) (a : Accept o (i+1) k t) (b : Accept o k j (-t)) :
    Accept o i j 0 := by
  have u := reflex T (Nat.lt_of_lt_of_le q.lt q.mx) h
  have f := guard_neg a.shape (by rw [u.2,e]; rfl)
  have g : Good o ⟨i,j⟩ := ⟨q.lt,q.mx,q.odd,by
    dsimp; rw [b.level,a.level,u.1]; omega⟩
  obtain ⟨A,l⟩ := a
  obtain ⟨B,r⟩ := b
  refine ⟨_,twoChildren (r := port i j 0) g l r i (.left rfl rfl rfl rfl)
    (.fork false (o.col (i+1)) (o.col i) (o.col k) (o.col j) t) ?_⟩
  intro p v
  simp [cost,Tile.ports,Tile.marks,letter,read,face,back,
    Port.use,Port.g,bound,port,e,h,u.2,f]
  omega

theorem top_neg (T : Turns o) (q : Span o i (j+1)) (e : o.pos i = false)
    (h : o.atom j = 3) (free : i = 1 ∨ s = 0) (a : Accept o i k t)
    (b : Accept o k j (-t)) : Accept o i (j+1) s := by
  have u := reflex T q.mx h
  have f := guard_neg a.shape e
  have zj := guard_pos b.shape f
  have g : Good o ⟨i,j+1⟩ := ⟨q.lt,q.mx,q.odd,by
    dsimp; rw [u.1,b.level,a.level]; omega⟩
  obtain ⟨A,l⟩ := a
  obtain ⟨B,r⟩ := b
  refine ⟨_,twoChildren (r := port i (j+1) s) g l r j (.right rfl rfl rfl rfl)
    (.fork true (o.col j) (o.col (j+1)) (o.col k) (o.col i) t) ?_⟩
  intro p v
  rcases free with rfl|rfl <;> simp [cost,Tile.ports,Tile.marks,letter,read,face,back,
    Port.use,Port.g,bound,port,e,h,zj,f,T.low] <;> omega

theorem bottom_pos (T : Turns o) (q : Span o i (j+1)) (e : o.pos i = true)
    (h : o.atom j = 3) (a : Accept o i k s) (b : Accept o k j 0) :
    Accept o i (j+1) s := by
  have u := reflex T q.mx h
  have f := guard_pos a.shape e
  have zj := guard_neg b.shape f
  have g : Good o ⟨i,j+1⟩ := ⟨q.lt,q.mx,q.odd,by
    dsimp; rw [u.1,b.level,a.level]; omega⟩
  obtain ⟨A,l⟩ := a
  obtain ⟨B,r⟩ := b
  refine ⟨_,twoChildren (r := port i (j+1) s) g l r j (.right rfl rfl rfl rfl)
    (.fork false (o.col (j+1)) (o.col j) (o.col i) (o.col k) (-s)) ?_⟩
  intro p v
  simp [cost,Tile.ports,Tile.marks,letter,read,face,back,
    Port.use,Port.g,bound,port,e,h,zj,f]
  omega

theorem bottom_neg (T : Turns o) (q : Span o i j) (e : o.pos i = false)
    (h : o.atom i = 3) (a : Accept o (i+1) k 0) (b : Accept o k j s) :
    Accept o i j s := by
  have u := reflex T (Nat.lt_of_lt_of_le q.lt q.mx) h
  have f := guard_pos a.shape (by rw [u.2,e]; rfl)
  have g : Good o ⟨i,j⟩ := ⟨q.lt,q.mx,q.odd,by
    dsimp; rw [b.level,a.level,u.1]; omega⟩
  obtain ⟨A,l⟩ := a
  obtain ⟨B,r⟩ := b
  refine ⟨_,twoChildren (r := port i j s) g l r i (.left rfl rfl rfl rfl)
    (.fork true (o.col i) (o.col (i+1)) (o.col j) (o.col k) s) ?_⟩
  intro p v
  simp [cost,Tile.ports,Tile.marks,letter,read,face,back,
    Port.use,Port.g,bound,port,e,h,u.2,f]
  omega

end Morgan.Sweep
