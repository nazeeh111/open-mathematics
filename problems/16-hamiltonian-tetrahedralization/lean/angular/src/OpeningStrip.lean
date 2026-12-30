import OpeningOrder

/-!
# Correctly ordering an expanded old side

The input is a list of physical vertices and two unordered poles. The
only tests are actual triangle incidence, distinct poles and absence
of a backtrack. The projected orientation of the first base determines
the consistent order of the two poles for the entire strip.
-/

noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
namespace PlaneCharge.Spatial

variable {ι : Type} {Q F : Finset Space} {R : HullRows Q ι} {u : ι}
    {p x y a b z : Space} {C : Chart R u} {T : Set (Finset Space)}
    {zs : List Space}

def Bases (x : Space) : List Space → Space → List (Space × Space)
  | [], y => [(x,y)]
  | z::zs, y => (x,z) :: Bases z zs y

structure Band (T : Set (Finset Space)) (x y a b : Space) (zs : List Space) : Prop where
  distinct : a ≠ b
  simple : (x :: (zs ++ [y])).Nodup
  faces : ∀ v ∈ Bases x zs y,
    ({v.1,v.2,a} : Finset Space) ∈ T ∧ ({v.1,v.2,b} : Finset Space) ∈ T

theorem Band.first (h : Band T x y a b zs) :
    ({x,zs.headD y,a} : Finset Space) ∈ T ∧ ({x,zs.headD y,b} : Finset Space) ∈ T := by
  cases zs with
  | nil => exact h.faces (x,y) List.mem_cons_self
  | cons t ts => exact h.faces (x,t) List.mem_cons_self

theorem Band.tail (h : Band T x y a b (z::zs)) : Band T z y a b zs :=
  ⟨h.distinct,(List.nodup_cons.mp h.simple).2,
    fun v hv => h.faces v (List.mem_cons_of_mem _ hv)⟩

theorem Band.back (h : Band T x y a b zs) :
    ({y,zs.getLastD x,a} : Finset Space) ∈ T ∧ ({y,zs.getLastD x,b} : Finset Space) ∈ T := by
  induction zs generalizing x with
  | nil =>
    change ({y,x,a} : Finset Space) ∈ T ∧ ({y,x,b} : Finset Space) ∈ T
    rw [Finset.insert_comm y x,Finset.insert_comm y x]
    exact h.first
  | cons t ts ih =>
    rw [List.getLastD_cons]
    exact ih h.tail

theorem Band.swap (h : Band T x y a b zs) : Band T x y b a zs :=
  ⟨h.distinct.symm,h.simple,fun v hv => (h.faces v hv).symm⟩

theorem Band.no_backtrack (h : Band T x y a b (z::zs)) : x ≠ zs.headD y := by
  intro eq
  have no := (List.nodup_cons.mp h.simple).1
  apply no
  rw [eq]
  cases zs <;> simp

theorem Band.intermediate (base : SurfaceAway R u T)
    (h : Band T x y a b zs) (hz : z ∈ zs) : z ∈ Q := by
  induction zs generalizing x with
  | nil => cases hz
  | cons v vs ih =>
    rcases List.mem_cons.mp hz with e|mem
    · subst z
      exact (triple_sites base h.first.1).2.1
    · exact ih h.tail mem

theorem map_bases (f : Space → Point) (x y : Space) (zs : List Space) :
    links (f x) (zs.map f) (f y) =
      (Bases x zs y).map (fun v => (f v.1,f v.2)) := by
  induction zs generalizing x with
  | nil => rfl
  | cons z us ih => rw [List.map_cons,links,Bases,List.map_cons,ih]

/-- A consistent pole order is propagated by comparing the two
triangles along the edge from each new site to the first pole. -/
theorem Band.orient [Fintype ι] (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q)
    (h : Band T x y a b zs)
    (sign : 0 < area (loc C p x) (loc C p (zs.headD y)) (loc C p a)) :
    Oriented (loc C p a) (loc C p b) (loc C p x) (zs.map (loc C p)) (loc C p y) := by
  induction zs generalizing x with
  | nil =>
    have e : Side (loc C p x) (loc C p y) (loc C p a) (loc C p b) :=
      ⟨sign,opposite s base op vertices h.first.1 h.first.2 h.distinct sign⟩
    intro v hv
    have hit := List.mem_singleton.mp hv
    subst v
    exact e
  | cons z us ih =>
    change 0 < area (loc C p x) (loc C p z) (loc C p a) at sign
    have e : Side (loc C p x) (loc C p z) (loc C p a) (loc C p b) :=
      ⟨sign,opposite s base op vertices h.first.1 h.first.2 h.distinct sign⟩
    have e1 : ({z,a,x} : Finset Space) = {x,z,a} := by
      ext t
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    have tri : ({z,a,x} : Finset Space) ∈ T := by rw [e1]; exact h.first.1
    have next : ({z,a,us.headD y} : Finset Space) ∈ T := by
      rw [Finset.pair_comm a (us.headD y)]
      exact h.tail.first.1
    have pos : 0 < area (loc C p z) (loc C p a) (loc C p x) := by
      rwa [cyclic (loc C p x)]
    have good := opposite s base op vertices tri next h.no_backtrack pos
    intro v hv
    rw [List.map_cons,links] at hv
    rcases List.mem_cons.mp hv with eq|rest
    · subst v; exact e
    · exact ih h.tail good v rest

/-- Select the actual orientation test, with no sign hypothesis. -/
def turnOver (f : Space → Point) (x y a : Space) (zs : List Space) : Bool :=
  decide (area (f x) (f (zs.headD y)) (f a) < 0)

def segmentStrip (f : Space → Point) (x y a b : Space) (zs : List Space) : Strip :=
  ⟨f x,f y,if turnOver f x y a zs then f b else f a,
    if turnOver f x y a zs then f a else f b,zs.map f⟩

theorem Band.valid [Fintype ι] (C : Chart R u) (s : Stacked p R u) (base : SurfaceAway R u T)
    (op : Opening R u F) (vertices : IsVertexSet Q) (h : Band T x y a b zs) :
    (segmentStrip (loc C p) x y a b zs).Valid := by
  unfold segmentStrip Strip.Valid
  dsimp only
  have ne := triangle_area C s base h.first.1
  rcases lt_or_gt_of_ne ne with neg | pos
  · rw [show turnOver (loc C p) x y a zs = true from decide_eq_true neg]
    have rev : ({zs.headD y,x,a} : Finset Space) ∈ T := by
      rw [Finset.insert_comm]; exact h.first.1
    have rev' : ({zs.headD y,x,b} : Finset Space) ∈ T := by
      rw [Finset.insert_comm]; exact h.first.2
    have neg' : 0 < area (loc C p (zs.headD y)) (loc C p x) (loc C p a) := by
      rw [cyclic (loc C p a),cyclic (loc C p x) (loc C p a),flip (loc C p x) (loc C p (zs.headD y)),neg_pos]
      exact neg
    have pos' := opposite s base op vertices rev rev' h.distinct neg'
    rw [cyclic (loc C p x)] at pos'
    exact h.swap.orient s base op vertices pos'
  · rw [show turnOver (loc C p) x y a zs = false from decide_eq_false (not_lt_of_ge pos.le)]
    exact h.orient s base op vertices pos

#print axioms Band.orient
#print axioms Band.valid
end PlaneCharge.Spatial
