import Blocks

/-! The layer check for moving groups of horizontal columns. A local
rectangle can itself be filled by any previously checked layout. -/

namespace PalletLoading.Layers
open Grids Blocks Lines Samples

variable {a b W H n : ℕ}

structure Layer (a b : ℕ) where
  lo : ℕ
  hi : ℕ
  pieces : List (Part a b)

def side (x y : Part a b) : Prop :=
  x.rect.x + x.rect.w ≤ y.rect.x ∨ y.rect.x + y.rect.w ≤ x.rect.x

def fits (W H : ℕ) (u : Layer a b) : Prop :=
  u.lo + a ≤ u.hi ∧
  (∀ x ∈ u.pieces, Within W H x.rect ∧ u.lo ≤ x.rect.y ∧
    x.rect.y + x.rect.h ≤ u.hi + a) ∧
  u.pieces.Pairwise side

/-- A long continuation must keep the same span. All other possible
contacts are checked on just the boundary row. -/
def link (u v : Layer a b) : Prop :=
  u.hi = v.lo ∧
  (∀ x ∈ u.pieces, u.hi+1 < x.rect.y+x.rect.h →
    ∃ y ∈ v.pieces, y.rect.x = x.rect.x ∧ y.rect.w = x.rect.w ∧
      x.rect.y+x.rect.h = y.rect.y) ∧
  (∀ x ∈ u.pieces, u.hi < x.rect.y+x.rect.h →
    ∀ y ∈ v.pieces, y.rect.y = u.hi → side x y)

def joins : List (Layer a b) → Prop
  | [] => True
  | [_] => True
  | u::v::us => link u v ∧ joins (v::us)

def layout : List (Layer a b) → List (Part a b)
  | [] => []
  | u::us => u.pieces ++ layout us

def checked (W H : ℕ) (us : List (Layer a b)) : Prop :=
  (∀ u ∈ us, fits W H u) ∧ joins us

private theorem peers (xs : List (Part a b)) (h : xs.Pairwise side)
    (x y : Part a b) (hx : x ∈ xs) (hy : y ∈ xs) :
    x=y ∨ side x y := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with ex|ix
    · subst x
      rcases List.mem_cons.mp hy with ey|iy
      · exact .inl ey.symm
      · exact .inr (h.1 y iy)
    rcases List.mem_cons.mp hy with ey|iy
    · subst y
      exact .inr (Or.symm (h.1 x ix))
    exact ih h.2 ix iy

theorem adjacent {u v : Layer a b} (ok : fits W H v) (ad : link u v)
    {x y : Part a b} (hx : x ∈ u.pieces) (hy : y ∈ v.pieces) :
    Apart x.rect y.rect := by
  have bot := (ok.2.1 y hy).2.1
  have seam := ad.1
  by_cases top : u.hi+1 < x.rect.y+x.rect.h
  · obtain ⟨z,hz,e1,e2,e3⟩ := ad.2.1 x hx top
    rcases peers _ ok.2.2 z y hz hy with rfl|away
    · unfold Apart
      omega
    unfold side at away
    unfold Apart
    omega
  by_cases edge : x.rect.y+x.rect.h ≤ y.rect.y
  · unfold Apart
    omega
  have away := ad.2.2 x hx (by omega) y hy (by omega)
  unfold side at away
  unfold Apart
  omega

private theorem drop {u : Layer a b} {us : List (Layer a b)}
    (h : checked W H (u::us)) : checked W H us := by
  refine ⟨fun v hv => h.1 v (List.mem_cons_of_mem _ hv),?_⟩
  cases us with
  | nil => trivial
  | cons v vs => exact h.2.2

private theorem lower (us : List (Layer a b)) (z : ℕ)
    (h : checked W H us) (base : ∀ u vs, us=u::vs → z ≤ u.lo)
    (x : Part a b) (hx : x ∈ layout us) : z ≤ x.rect.y := by
  induction us with
  | nil => simp [layout] at hx
  | cons u us ih =>
    have start := base u us rfl
    have ok := h.1 u (by simp)
    rw [layout,List.mem_append] at hx
    rcases hx with hx|hx
    · exact le_trans start (ok.2.1 x hx).2.1
    refine ih (drop h) ?_ hx
    intro v vs eq
    subst us
    have next : link u v := h.2.1
    have he := next.1
    have hu := ok.1
    omega

theorem sound (us : List (Layer a b)) (h : checked W H us) :
    Valid W H (layout us) := by
  induction us with
  | nil => simp [Valid,layout]
  | cons u us ih =>
    have head := h.1 u (by simp)
    have tail := ih (drop h)
    rw [layout]
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with left|right
      · exact (head.2.1 x left).1
      · exact tail.1 x right
    rw [List.pairwise_append]
    refine ⟨head.2.2.imp ?_,tail.2,?_⟩
    · intro x y e
      unfold Apart
      unfold side at e
      omega
    intro x hx y hy
    cases us with
    | nil => simp [layout] at hy
    | cons v vs =>
      have ln : link u v := h.2.1
      have vv := h.1 v (by simp)
      rw [layout,List.mem_append] at hy
      rcases hy with hv|hv
      · exact adjacent vv ln hx hv
      have by0 : v.hi ≤ y.rect.y := by
        refine lower vs _ (drop (drop h)) ?_ y hv
        intro w ws eq
        subst vs
        have ln2 : link v w := (drop h).2.1
        exact le_of_eq ln2.1
      have endx := (head.2.1 x hx).2.2
      have step := vv.1
      have seam := ln.1
      unfold Apart
      omega

theorem exact_count (us : List (Layer a b)) (h : checked W H us)
    (ap : 0<a) (bp : 0<b)
    (tight : W*H < (((layout us).map Part.count).sum+1)*(a*b)) :
    RealPacks W H a b n ↔ n ≤ ((layout us).map Part.count).sum :=
  criterion _ (sound us h) ap bp tight

#print axioms adjacent
#print axioms sound
#print axioms exact_count
end PalletLoading.Layers
