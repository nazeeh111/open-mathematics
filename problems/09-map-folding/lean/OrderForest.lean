import PhysicalGrid

/-!
A compact way to check a large positive witness. A side has an
ordered forest of intervals. Each node records one pair of ranks, the
forest strictly inside it and the forest to its right. Membership
requires a single descent. No precomputed order or tree is trusted.
-/

namespace ThreeRows.Physical
open MapFolding

inductive Forest where
  | nil
  | node (x y : Nat) (inside later : Forest)

namespace Forest

def valid : Forest → Nat → Nat → Bool
  | nil, _, _ => true
  | node a b i j, lo, hi =>
    decide (lo ≤ a ∧ a < b ∧ b < hi) && i.valid (a+1) b && j.valid (b+1) hi

def has : Forest → Nat → Nat → Bool
  | nil, _, _ => false
  | node a b i j, x, y =>
    if x == a then y == b else if x < b then i.has x y else j.has x y

private theorem split_has {a b i j x y}
    (h : (node a b i j).has x y) :
    (x = a ∧ y = b) ∨ i.has x y ∨ j.has x y := by
  rw [has] at h
  split at h
  · simp_all
  split at h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem bounds {t : Forest} {lo hi x y : Nat}
    (v : t.valid lo hi) (h : t.has x y) : lo ≤ x ∧ x < y ∧ y < hi := by
  induction t generalizing lo hi with
  | nil => simp [has] at h
  | node a b i j ii jj =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
    rcases split_has h with ab|ih|jh
    · omega
    · have := ii v.1.2 ih
      omega
    · have := jj v.2 jh
      omega

theorem separate {t : Forest} {lo hi x y u v : Nat}
    (ok : t.valid lo hi) (h : t.has x y) (g : t.has u v) :
    ¬ (x < u ∧ u < y ∧ y < v) := by
  induction t generalizing lo hi with
  | nil => simp [has] at h
  | node a b i j ii jj =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have inner := @bounds i (a+1) b
    have outer := @bounds j (b+1) hi
    rcases split_has h with h|h|h
    · rcases split_has g with g|g|g
      · omega
      · have := inner ok.1.2 g; omega
      · have := outer ok.2 g; omega
    · have hx := inner ok.1.2 h
      rcases split_has g with g|g|g
      · omega
      · exact ii ok.1.2 h g
      · have := outer ok.2 g; omega
    · have hx := outer ok.2 h
      rcases split_has g with g|g|g
      · omega
      · have := inner ok.1.2 g; omega
      · exact jj ok.2 h g

end Forest

def certified {n} (t : Side → Forest) (r : Cell n → Nat) (e : Crease n) : Bool :=
  (t e.side).has (r e.lower) (r e.upper)

theorem stack_of_forest {n} (hn : 0 < n) (m : Assignment n) (r : Cell n → Nat)
    (inv : Nat → Nat) (t : Side → Forest)
    (points : ∀ i : Fin 3, ∀ j : Fin n, inv (r (i,j)) = index (i,j))
    (trees : ∀ s, (t s).valid 0 (3*n))
    (horiz : ∀ i : Fin 2, ∀ j : Fin n, certified t r (m.horizontal (i,j)))
    (vert : ∀ i : Fin 3, ∀ j : Fin (n-1), certified t r (m.vertical (i,j))) :
    ValidStack m (fun a b => r a < r b) := by
  have all (e : Segment n) : (t (m.segment e).side).has
      (r (m.segment e).lower) (r (m.segment e).upper) := by
    cases e with
    | inl x => exact horiz x.1 x.2
    | inr x => exact vert x.1 x.2
  refine ⟨fun _ => Nat.lt_irrefl _,fun {_ _ _} h g => Nat.lt_trans h g,?_,?_,?_⟩
  · intro a b ne
    have diff : r a ≠ r b := by
      intro eq
      have h : index a = index b :=
        (points a.1 a.2).symm.trans ((congrArg inv eq).trans (points b.1 b.2))
      apply ne
      simpa using congrArg (vertex hn) h
    exact Nat.lt_or_gt_of_ne diff
  · intro e
    exact (Forest.bounds (trees _) (all e)).2.1
  · intro e g same
    have h := all e
    have k := all g
    rw [same] at h
    exact fun bad => bad.elim (Forest.separate (trees _) h k) (Forest.separate (trees _) k h)

end ThreeRows.Physical
