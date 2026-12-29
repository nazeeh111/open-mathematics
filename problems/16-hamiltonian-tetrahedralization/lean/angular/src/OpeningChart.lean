import PlaneSide
import Mathlib.Tactic.Abel
import MarkedFlipTraversal

/-!
# Reading the actual perspective projection in two coordinates

The chart is a linear coordinate pair injective on the opening plane.
One always exists by deleting a coordinate with nonzero normal coefficient.
All locations below use the rational ray parameter from Stacked.project.
-/

noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.MarkedFlip
namespace PlaneCharge.Spatial

variable {ι : Type} {Q F X Y : Finset Space} {R : HullRows Q ι} {u : ι}
    {p x y a b : Space}

structure Chart (R : HullRows Q ι) (u : ι) where
  read : Space →ₗ[ℝ] Point
  faithful : InjOn read {x | R.h u x = R.b u}

def axes (i j : Fin 3) : Space →ₗ[ℝ] Point :=
  (LinearMap.proj i).prod (LinearMap.proj j)

theorem axis_chart (L : Space →ₗ[ℝ] ℝ) (h : ∃ v, L v ≠ 0) :
    ∃ i j : Fin 3, ∀ a b : Space, L a = L b → axes i j a = axes i j b → a = b := by
  let e₀ : Space := ![1,0,0]
  let e₁ : Space := ![0,1,0]
  let e₂ : Space := ![0,0,1]
  have split (x : Space) : L x = x 0 * L e₀ + x 1 * L e₁ + x 2 * L e₂ := by
    have eq : x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
      funext i
      fin_cases i <;> simp [e₀,e₁,e₂]
    exact (congrArg L eq).trans (by simp [map_add,map_smul,smul_eq_mul])
  by_cases zero : L e₀ = 0
  · by_cases one : L e₁ = 0
    · have two : L e₂ ≠ 0 := by
        intro dead
        obtain ⟨v,hv⟩ := h
        exact hv (by rw [split,zero,one,dead]; ring)
      refine ⟨0,1,?_⟩
      intro a b le eq
      have a0 : a 0 = b 0 := congrArg Prod.fst eq
      have a1 : a 1 = b 1 := congrArg Prod.snd eq
      rw [split a,split b,a0,a1] at le
      have a2 := mul_right_cancel₀ two (add_left_cancel le)
      funext j
      fin_cases j
      · exact a0
      · exact a1
      · exact a2
    · refine ⟨0,2,?_⟩
      intro a b le eq
      have a0 : a 0 = b 0 := congrArg Prod.fst eq
      have a2 : a 2 = b 2 := congrArg Prod.snd eq
      rw [split a,split b,a0,a2] at le
      have a1 := mul_right_cancel₀ one (add_left_cancel (add_right_cancel le))
      funext j
      fin_cases j
      · exact a0
      · exact a1
      · exact a2
  · refine ⟨1,2,?_⟩
    intro a b le eq
    have a1 : a 1 = b 1 := congrArg Prod.fst eq
    have a2 : a 2 = b 2 := congrArg Prod.snd eq
    rw [split a,split b,a1,a2] at le
    have a0 := mul_right_cancel₀ zero (add_right_cancel (add_right_cancel le))
    funext j
    fin_cases j
    · exact a0
    · exact a1
    · exact a2

theorem exists_chart (s : Stacked p R u) : Nonempty (Chart R u) := by
  obtain ⟨v,hv⟩ := s.nonempty
  have le := (R.describes v).mp (subset_convexHull ℝ _ hv) u
  have witness : ∃ y, R.h u y ≠ 0 :=
    ⟨p-v,by rw [map_sub]; exact sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt le s.beyond))⟩
  obtain ⟨i,j,test⟩ := axis_chart (R.h u) witness
  exact ⟨axes i j,fun a ha b hb => test a b ((show R.h u a = R.b u from ha).trans
    (show R.h u b = R.b u from hb).symm)⟩

def loc (C : Chart R u) (p x : Space) := C.read (Stacked.project p R u x)

variable {C : Chart R u}

theorem on_segment (s : Stacked p R u) (hx : x ∈ Q) :
    Stacked.project p R u x ∈ segment ℝ p x := by
  obtain ⟨t,ht,le,eq⟩ := (s.projection hx).1
  refine ⟨1-t,t,sub_nonneg.mpr le,ht.le,sub_add_cancel _ _,?_⟩
  rw [eq,rayPoint,sub_smul,one_smul,smul_sub]
  abel

theorem unique_cut (s : Stacked p R u) (hx : x ∈ Q)
    (hy : y ∈ segment ℝ p x) (tight : R.h u y = R.b u) :
    y = Stacked.project p R u x := by
  obtain ⟨a,b,_,_,sum,rfl⟩ := hy
  obtain ⟨c,d,_,_,sum',eq⟩ := on_segment s hx
  have e := (s.projection hx).2
  rw [← eq] at e
  simp only [map_add,map_smul,smul_eq_mul] at tight e
  have le := (R.describes x).mp (subset_convexHull ℝ _ hx) u
  have diff : R.h u p - R.h u x ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt le s.beyond)).ne'
  have ac : a = c := by
    apply mul_right_cancel₀ diff
    linear_combination tight - e - (R.h u x)*sum + (R.h u x)*sum'
  have bd : b = d := by linarith only [sum,sum',ac]
  rw [ac,bd,eq]

theorem opening_fixed (s : Stacked p R u) (op : Opening R u F) (hx : x ∈ F) :
    Stacked.project p R u x = x :=
  (unique_cut s (op.sites hx) (right_mem_segment ℝ p x)
    ((op.facet _ (op.sites hx)).mpr hx)).symm

theorem in_opening (s : Stacked p R u) (op : Opening R u F) (hx : x ∈ Q) :
    Stacked.project p R u x ∈ convexHull ℝ (F : Set Space) := by
  apply op.section _ (s.projection hx).2
  apply (R.describes _).mpr
  intro i
  by_cases eq : i = u
  · subst i; exact (s.projection hx).2.le
  · have half : Convex ℝ {v | R.h i v ≤ R.b i} := convex_halfSpace_le (R.h i).isLinear _
    exact half.segment_subset ((s.below _ eq).le)
      ((R.describes x).mp (subset_convexHull ℝ _ hx) i) (on_segment s hx)

theorem in_flat_opening (C : Chart R u) (s : Stacked p R u)
    (op : Opening R u F) (hx : x ∈ Q) :
    loc C p x ∈ convexHull ℝ (loc C p '' (F : Set Space)) := by
  have e : loc C p '' (F : Set Space) = C.read '' (F : Set Space) :=
    Set.image_congr (fun v hv => congrArg C.read (opening_fixed s op hv))
  rw [e,← C.read.image_convexHull]
  exact ⟨_,in_opening s op hx,rfl⟩

/-- All points of a projected simplex have lifts on the opening
hyperplane in the original cone over the simplex. -/
theorem lift_point (s : Stacked p R u) (sub : X ⊆ Q) {r : Point}
    (inside : r ∈ convexHull ℝ (loc C p '' (X : Set Space))) :
    ∃ y : Space, y ∈ convexHull ℝ (↑(insert p X) : Set Space) ∧
      R.h u y = R.b u ∧ C.read y = r := by
  let P := Stacked.project p R u
  have e : loc C p '' (X : Set Space) = C.read '' (P '' (X : Set Space)) := by
    rw [Set.image_image]
    rfl
  rw [e,← C.read.image_convexHull] at inside
  obtain ⟨y,hy,rfl⟩ := inside
  refine ⟨y,?_,?_,rfl⟩
  · refine convexHull_min ?_ (convex_convexHull _ _) hy
    rintro _ ⟨z,hz,rfl⟩
    apply segment_subset_convexHull (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hz)
    exact on_segment s (sub hz)
  · refine convexHull_min ?_ (convex_hyperplane (R.h u).isLinear (R.b u)) hy
    rintro _ ⟨z,hz,rfl⟩
    exact (s.projection (sub hz)).2

theorem cross_iff (C : Chart R u) (s : Stacked p R u)
    (hx : x ∈ Q) (hy : y ∈ Q) (ha : a ∈ Q) (hb : b ∈ Q) :
    Cross (loc C p x) (loc C p y) (loc C p a) (loc C p b) ↔
    (openSegment ℝ (Stacked.project p R u x) (Stacked.project p R u y) ∩
      openSegment ℝ (Stacked.project p R u a) (Stacked.project p R u b)).Nonempty := by
  let P := Stacked.project p R u
  have mem (i j : Space) (hi : i ∈ Q) (hj : j ∈ Q) {v : ℝ} {w : ℝ} (sum : v+w=1) :
      v • P i + w • P j ∈ {z | R.h u z = R.b u} := by
    change R.h u _ = _
    simp only [P,map_add,map_smul,smul_eq_mul,(s.projection hi).2,(s.projection hj).2,
      ← add_mul,sum,one_mul]
  constructor
  · rintro ⟨_,⟨r,t,hr,ht,one,rfl⟩,⟨v,w,hv,hw,total,eq⟩⟩
    refine ⟨_,⟨r,t,hr,ht,one,rfl⟩,v,w,hv,hw,total,?_⟩
    apply C.faithful (mem a b ha hb total) (mem x y hx hy one)
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    exact eq
  · rintro ⟨_,⟨r,t,hr,ht,one,rfl⟩,⟨v,w,hv,hw,total,eq⟩⟩
    refine ⟨_,⟨r,t,hr,ht,one,rfl⟩,v,w,hv,hw,total,?_⟩
    simpa only [loc,map_add,map_smul] using congrArg C.read eq

#print axioms exists_chart
#print axioms in_opening
#print axioms lift_point
#print axioms cross_iff

end PlaneCharge.Spatial
