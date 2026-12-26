import StackSpace

/-! A nonzero difference between active layers is represented by
successive accessible places in alternating page chambers. Each new
place lies beyond the hull of all earlier places and the lower layer. -/
namespace Morgan.Stack
open Sweep

def stepSign (s : Int) : Int := if s > 0 then 1 else -1

def Side (p : Bool) (s : Int) (l r x : Nat) :=
  if right (-stepSign s) p then r < x else x < l

inductive Walk (P : Pages) (a : Wall) : Bool → Nat → Nat → Nat → Int → Prop where
  | endAt {p l r x} (low : a.lo < l) (high : r < a.hi)
      (eq : p = a.page) (port : Room P p x a.lo) : Walk P a p l r x 0
  | via {p l r x s t} (nz : s ≠ 0) (side : Side p s l r t) (port : Room P p x t)
      (rest : Walk P a (!p) (min l t) (max r t) t (s - stepSign s)) :
      Walk P a p l r x s

def Door (P : Pages) (a b : Wall) (s : Int) := Walk P a b.page b.lo b.hi b.lo s

variable {P Q : Pages} {a b : Wall} {p : Bool} {l r x z : Nat} {s : Int}
  {f : Nat → Nat}

theorem Walk.bounds (w : Walk P a p l r x s) : a.lo < l ∧ r < a.hi := by
  induction w with
  | endAt u v => exact ⟨u,v⟩
  | via _ _ _ _ ih => omega

theorem Door.wrap (w : Door P a b s) : a.wrap b := Walk.bounds w

theorem Door.clear (w : Door P a b 0) : b.page = a.page ∧ Room P b.page b.lo a.lo := by
  cases w with
  | endAt _ _ e h => exact ⟨e,h⟩
  | via nz => exact False.elim (nz rfl)

theorem Walk.first (w : Walk P a p l r x s) (nz : s ≠ 0) :
    ∃ t, Side p s l r t ∧ Room P p x t ∧
      Walk P a (!p) (min l t) (max r t) t (s - stepSign s) := by
  cases w with
  | endAt => contradiction
  | via _ u v k => exact ⟨_,u,v,k⟩

theorem Side.remote (d : Side p s l r x) : Remote l r x := by
  unfold Side at d
  unfold Remote
  split at d <;> omega

structure Bounds (f : Nat → Nat) (l r u v : Nat) : Prop where
  low : ∀ z, z < l → f z < u
  high : ∀ z, r < z → v < f z

theorem Bounds.expand {u v t} (h : Bounds f l r u v) (m : Strict f) :
    Bounds f (min l t) (max r t) (min u (f t)) (max v (f t)) := by
  constructor
  · intro k hk
    have := h.low k (by omega)
    have := m (a := k) (b := t) (by omega)
    omega
  intro k hk
  have := h.high k (by omega)
  have := m (a := t) (b := k) (by omega)
  omega

theorem Walk.rebase {u v x'} (w : Walk P a p l r x s) (m : Strict f)
    (bd : Bounds f l r u v)
    (leg : ∀ z, Remote l r z → Room P p x z → Room Q p x' (f z))
    (far : ∀ k y z, Remote l r y → Remote l r z → Room P k y z → Room Q k (f y) (f z)) :
    Walk Q (a.map f) p u v x' s := by
  induction w generalizing u v x' with
  | endAt low high eq port =>
    exact .endAt (bd.low _ low) (bd.high _ high) eq (leg _ (.inl low) port)
  | @via p l r x s t nz side port rest ih =>
    have h := side.remote
    have k : Side p s u v (f t) := by
      unfold Side at side ⊢
      split at side <;> rename_i e
      · rw [if_pos e]; exact bd.high _ side
      · rw [if_neg e]; exact bd.low _ side
    have away (i) (e : Remote (min l t) (max r t) i) : Remote l r i := by
      unfold Remote at *
      omega
    exact .via nz k (leg _ h port) (ih (bd.expand m)
      (fun z zh => far _ _ _ h (away _ zh))
      (fun q i j si sj => far q i j (away _ si) (away _ sj)))

theorem Door.rebase {b'} (w : Door P a b s) (m : Strict f)
    (bd : Bounds f b.lo b.hi b'.lo b'.hi) (eq : b'.page = b.page)
    (leg : ∀ z, Remote b.lo b.hi z → Room P b.page b.lo z → Room Q b.page b'.lo (f z))
    (far : ∀ k y z, Remote b.lo b.hi y → Remote b.lo b.hi z →
      Room P k y z → Room Q k (f y) (f z)) :
    Door Q (a.map f) b' s := by
  unfold Door
  rw [eq]
  exact Walk.rebase w m bd leg far

theorem Door.map (w : Door P a b s) (m : Strict f) :
    Door (lift f P) (a.map f) (b.map f) s :=
  w.rebase m ⟨fun _ e => m e,fun _ e => m e⟩ rfl
    (fun _ _ h => Room.map h m) (fun _ _ _ _ _ h => Room.map h m)

theorem inside_insert {Q : Pages} {i j} (bnd : Within Q i j)
    (p0 : j < l ∨ r < i) (ok : l ≤ r) (h : Room P p l r) : Room (union P Q) p l r := by
  exact Room.add (Q:=Q) h (remote_room (P := Q) (p := p) bnd (by unfold Remote; omega) (by unfold Remote; omega))

theorem Door.outside {i j} (w : Door P a b s) (k : Within Q i j) (l : b.lo < i) (r : j < b.hi) :
    Door (union P Q) a b s := by
  have z {y} (hy : Remote b.lo b.hi y) : Remote i j y := by unfold Remote at *; omega
  exact Door.rebase (b' := b) w (f := id) (fun h => h) ⟨fun _ h => h,fun _ h => h⟩ rfl
    (fun _ e h => Room.add (Q := Q) h (remote_room (P := Q) (p := b.page) k (.inl l) (z e)))
    (fun q _ _ e v h => Room.add (Q := Q) h (remote_room (P := Q) (p := q) k (z e) (z v)))

theorem Walk.confined (w : Walk P a p l r x s) (lx : l ≤ x) (rx : x ≤ r)
    (keep : ∀ q u v, a.lo ≤ u → u < a.hi → a.lo ≤ v → v < a.hi →
      Room P q u v → Room Q q u v) : Walk Q a p l r x s := by
  induction w with
  | endAt low high eq port =>
    exact .endAt low high eq (keep _ _ _ (by omega) (by omega) (Nat.le_refl _) (by omega) port)
  | via nz side port rest ih =>
    have := rest.bounds
    exact .via nz side (keep _ _ _ (by omega) (by omega) (by omega) (by omega) port)
      (ih (by omega) (by omega))

end Morgan.Stack
