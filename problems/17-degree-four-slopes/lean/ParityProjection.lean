import PolynomialGrowth
import ParityCover

set_option autoImplicit false

namespace DegreeFourSlopes.ParityProjection

open PolynomialGrowth (evaluate all_coefficients_zero_of_evaluation_zero)
open ParityCover (Proper boundaryAt difference ends masks_differ_at_most_one)

abbrev Point := Int × Int
abbrev Color := Fin 4

/-- The four directions used by the parity-mask placement. -/
def direction (c : Color) : Point :=
  if c = 0 then (1, 0) else if c = 1 then (0, 1) else if c = 2 then (1, 1) else (1, -1)

def normal (d p : Point) : Int := d.1 * p.2 - d.2 * p.1

def selected (c : Color) (bit : Bool) : Point :=
  if bit then direction c else (0, 0)

def addScaled (p q : Point) : Point := (p.1 + 4 * q.1, p.2 + 4 * q.2)

/-- In edge-list order, selected edge i contributes 4^i times its direction. -/
def point {E : Type} (color : E → Color) (mask : E → Bool) : List E → Point
  | [] => (0, 0)
  | e :: es => addScaled (selected (color e) (mask e)) (point color mask es)

def digit (query color : Color) (a b : Bool) : Int :=
  normal (direction query) (selected color a) -
    normal (direction query) (selected color b)

theorem digit_small :
    ∀ (query color : Color) (a b : Bool), -4 < digit query color a b ∧ digit query color a b < 4 := by
  decide +kernel

theorem digit_zero_iff :
    ∀ (query color : Color) (a b : Bool), digit query color a b = 0 ↔ a = b ∨ color = query := by
  decide +kernel

private theorem normal_addScaled (d p q : Point) :
    normal d (addScaled p q) = normal d p + 4 * normal d q := by
  simp only [normal, addScaled, Int.mul_add, Int.mul_sub]
  rw [show d.1 * (4 * q.2) = 4 * (d.1 * q.2) by ac_rfl,
    show d.2 * (4 * q.1) = 4 * (d.2 * q.1) by ac_rfl]
  omega

theorem normal_difference_evaluation {E : Type} (color : E → Color) (a b : E → Bool)
    (edges : List E) (query : Color) :
    normal (direction query) (point color a edges) -
      normal (direction query) (point color b edges) =
      evaluate 4 (edges.map fun e => digit query (color e) (a e) (b e)) := by
  induction edges with
  | nil => simp [point, normal, evaluate]
  | cons e es ih =>
    rw [point, point, normal_addScaled, normal_addScaled, List.map_cons, evaluate]
    rw [← ih, Int.mul_sub]
    unfold digit
    omega

/-- Two mask placements are collinear in the queried direction exactly when
all changed edge bits have the corresponding color. -/
theorem normal_eq_iff {E : Type} (color : E → Color) (a b : E → Bool)
    (edges : List E) (query : Color) :
    normal (direction query) (point color a edges) = normal (direction query) (point color b edges) ↔
      ∀ e ∈ edges, a e ≠ b e → color e = query := by
  rw [← Int.sub_eq_zero, normal_difference_evaluation]
  constructor
  · intro h e he hbit
    have hbounds : ∀ c ∈ (edges.map fun e => digit query (color e) (a e) (b e)), -4 < c ∧ c < 4 := by
      intro c hc
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hc
      exact digit_small query (color f) (a f) (b f)
    have hzero := all_coefficients_zero_of_evaluation_zero 4 (by decide) _ hbounds h _
      (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact ((digit_zero_iff query (color e) (a e) (b e)).mp hzero).resolve_left hbit
  · intro h
    have hzero : ∀ e ∈ edges, digit query (color e) (a e) (b e) = 0 := by
      intro e he
      apply (digit_zero_iff query (color e) (a e) (b e)).mpr
      by_cases hbit : a e = b e
      · exact Or.inl hbit
      · exact Or.inr (h e he hbit)
    clear h
    induction edges with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, evaluate, hzero e (by simp),
        ih (fun f hf => hzero f (List.mem_cons.mpr (Or.inr hf)))]
      rfl

/-- The placement distinguishes every pair of masks that differ on a listed edge. -/
theorem point_eq_iff {E : Type} (color : E → Color) (a b : E → Bool) (edges : List E) :
    point color a edges = point color b edges ↔ ∀ e ∈ edges, a e = b e := by
  constructor
  · intro h e he
    by_cases hbit : a e = b e
    · exact hbit
    · have hq (query : Color) : color e = query :=
        ((normal_eq_iff color a b edges query).mp
          (congrArg (normal (direction query)) h)) e he hbit
      exact False.elim ((by decide : (0 : Color) ≠ 1) ((hq 0).symm.trans (hq 1)))
  · intro h
    induction edges with
    | nil => rfl
    | cons e es ih =>
      rw [point, point, h e (by simp), ih (fun f hf => h f (List.mem_cons.mpr (Or.inr hf)))]

/-- A pair with the same normal coordinate and a boundary difference of at
most two vertices can differ on at most one edge. -/
theorem collinear_masks_differ_at_most_one {E V : Type} [DecidableEq V]
    (endpoints : E → V × V) (color : E → Color)
    (loopless : ∀ e, (endpoints e).1 ≠ (endpoints e).2) (proper : Proper endpoints color)
    (vertices : List V) (hv : vertices.Nodup) (edges : List E) (he : edges.Nodup)
    (covers : ∀ e ∈ edges, ∀ v ∈ ends endpoints e, v ∈ vertices)
    (a b : E → Bool) (query : Color)
    (hNormal : normal (direction query) (point color a edges) =
      normal (direction query) (point color b edges))
    (hBound : (vertices.filter (fun v =>
      boundaryAt endpoints (edges.filter a) v != boundaryAt endpoints (edges.filter b) v)).length ≤ 2) :
    (difference edges a b).length ≤ 1 :=
  masks_differ_at_most_one endpoints color loopless proper vertices hv edges he covers a b query
    ((normal_eq_iff color a b edges query).mp hNormal) hBound

end DegreeFourSlopes.ParityProjection

#print axioms DegreeFourSlopes.ParityProjection.normal_eq_iff
#print axioms DegreeFourSlopes.ParityProjection.point_eq_iff
#print axioms DegreeFourSlopes.ParityProjection.collinear_masks_differ_at_most_one
