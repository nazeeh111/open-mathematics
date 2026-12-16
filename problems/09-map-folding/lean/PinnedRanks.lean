import PinnedWords

/-! Change only the four indicated ranks in a pinned block.
All comparisons between blocks, and all comparisons to a terminal
of the block, remain unchanged. -/
namespace ThreeRows.Pins
open Stamps Encoding

variable {t l : Nat} {r : Rank} {s : Setting t} {i : Fin t} {x y k : Nat} {b : Bool}

def twist (s : Setting t) (x : Nat) :=
  match value s x with
  | none => x
  | some b => 10*(x/10) + rotate b (x%10)

def internal (i : Fin t) (x : Nat) := V i 1 ≤ x ∧ x ≤ V i 8
def Shared (s : Setting t) (x y : Nat) :=
  ∃ i b, s i = some b ∧ internal i x ∧ internal i y

def startRank (i : Fin t) (b : Bool) := 20*i.val + (if b then 2 else 3)
def shifted (s : Setting t) (r : Rank) := fun x => r (twist s x)

theorem twist_v (p : s i = some b) (h : k < 10) :
    twist s (V i k) = V i (rotate b k) := by
  have e : V i k / 10 = i.val := by unfold V; omega
  simp only [twist,at_stamp _ _ h,p,e,Switch.vmod i h]
  rfl

theorem rot_eq (v : Bool) (k : Nat) :
    rotate v (rotate v k) = k ∧
    (rotate v k = k ∨ (base v ≤ k ∧ k < base v+4) ∧
      (base v ≤ rotate v k ∧ rotate v k < base v+4)) := by
  unfold rotate
  repeat' first | split | omega

theorem rotated (v : Bool) (h : k < 10) : rotate v k < 10 := by
  have a := (rot_eq v k).2
  unfold base at a
  split at a <;> omega

theorem moved (s : Setting t) (x : Nat) : twist s x = x ∨
    ∃ i b k, s i = some b ∧ x = V i k ∧ twist s x = V i (rotate b k) ∧
      (base b ≤ k ∧ k < base b+4) ∧
      (base b ≤ rotate b k ∧ rotate b k < base b+4) := by
  cases e : value s x with
  | none => exact .inl (by simp [twist,e])
  | some b =>
    obtain ⟨i,p,u⟩ := found e
    have eq := twist_v p (k := x%10) (by omega)
    rw [← u] at eq
    rcases (rot_eq b (x%10)).2 with d|d
    · rw [d,← u] at eq
      exact .inl eq
    · exact .inr ⟨_,_,_,p,u,eq,d⟩

theorem small_base (v : Bool) : 1 ≤ base v ∧ base v ≤ 3 := by cases v <;> decide

theorem involution (s : Setting t) (x : Nat) : twist s (twist s x) = x := by
  rcases moved s x with d|⟨i,v,k,p,u,e,_,g⟩
  · rw [d,d]
  · have := small_base v
    rw [e,twist_v p (by omega),(rot_eq _ _).1,← u]

theorem size (s : Setting t) (h : x < total t l) : twist s x < total t l := by
  rcases moved s x with d|⟨i,v,k,p,u,e,_,g⟩
  · rwa [d]
  · have := small_base v
    rw [e]
    exact var_total l i (by omega)

theorem outside_twist (out : ¬ internal i y) : ¬ internal i (twist s y) := by
  rcases moved s y with d|⟨j,v,k,p,u,e,h,g⟩
  · rwa [d]
  · have := small_base v
    unfold internal V at *
    omega

/-- Ranks of the four cells being permuted, relative to rank 20i. -/
def moves (b : Bool) (k : Nat) := base b ≤ k ∧ k < base b+4

def Places (r : Rank) (i : Fin t) (b : Bool) :=
  (∀ k, moves b k → startRank i b ≤ r (V i k) ∧ r (V i k) < startRank i b+4) ∧
  (∀ j < 4, ∃ k, moves b k ∧ r (V i k) = startRank i b+j)

structure Prepared (s : Setting t) (l : Nat) (r : Rank) : Prop where
  inj : ∀ i j, i < total t l → j < total t l → i ≠ j → r i ≠ r j
  pos : ∀ i b, s i = some b → Places r i b
  compare : ∀ i b, s i = some b → ∀ x < 10, ∀ y < 10,
    (r (V i x) < r (V i y) ↔ vrank b x < vrank b y)

theorem Prepared.new_inj (h : Prepared s l r) (hx : x < total t l)
    (hy : y < total t l) (ne : x ≠ y) : shifted s r x ≠ shifted s r y := by
  apply h.inj _ _ (size s hx) (size s hy)
  intro eq
  exact ne (by rw [← involution s x,eq,involution])

theorem Prepared.excluded (h : Prepared s l r) (p : s i = some b) (hy : y < total t l)
    (out : ¬ internal i y) : r y < startRank i b ∨ startRank i b+4 ≤ r y := by
  by_cases a : r y < startRank i b
  · exact .inl a
  by_cases d : startRank i b+4 ≤ r y
  · exact .inr d
  obtain ⟨k,m,e⟩ := (h.pos i _ p).2 (r y-startRank i b) (by omega)
  have := small_base b
  unfold moves at m
  have ne : V i k ≠ y := by unfold internal V at *; omega
  exact False.elim (h.inj _ _ (var_total l i (by omega)) hy ne (by omega))

theorem Prepared.one (h : Prepared s l r) (hy : y < total t l)
    (sep : ¬ Shared s x y) :
    (r (twist s x) < r y ↔ r x < r y) ∧ (r y < r (twist s x) ↔ r y < r x) := by
  rcases moved s x with d|⟨j,v,k,p,u,e,a,c⟩
  · simp [d]
  have out : ¬ internal j y := by
    have := small_base v
    exact fun inside => sep ⟨j,v,p,by unfold internal V at *; omega,inside⟩
  have f := h.excluded p hy out
  have low := (h.pos _ _ p).1 k a
  have high := (h.pos _ _ p).1 (rotate v k) c
  rw [u] at e ⊢
  rw [e]
  omega

theorem Prepared.pair (h : Prepared s l r) (hx : x < total t l) (hy : y < total t l)
    (sep : ¬ Shared s x y) :
    (shifted s r x < shifted s r y ↔ r x < r y) := by
  have away : ¬ Shared s x (twist s y) := by
    rintro ⟨i,v,p,a,c⟩
    exact outside_twist (s := s) (i := i) (y := y) (fun d => sep ⟨i,v,p,a,d⟩) c
  have rev : ¬ Shared s y x := by
    rintro ⟨i,v,p,a,c⟩
    exact sep ⟨i,v,p,c,a⟩
  exact (h.one (size s hy) away).1.trans (h.one hx rev).2

end ThreeRows.Pins
