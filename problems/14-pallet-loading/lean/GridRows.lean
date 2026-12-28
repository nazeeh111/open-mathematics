import GridLayers

/-! Arithmetic criteria for one row of the staggered construction.
The argument counts all vacancies, including any at the two ends. -/
namespace PalletLoading.Staggered
open Finset

variable {W a b d t n N v c : ℕ} {B X Y R L : ℕ → ℕ}

def right (a b t : ℕ) (B X : ℕ → ℕ) (j : ℕ) :=
  (t-B j)*b + X j*a

def left (a b t : ℕ) (B Y : ℕ → ℕ) (j : ℕ) :=
  (t-B (j+1))*b + Y j*a

def total (n : ℕ) (X : ℕ → ℕ) := ∑ j ∈ range n, X j

structure Row (a b d t n N : ℕ) (B X Y : ℕ → ℕ) : Prop where
  side : b = d*a+1
  start : B 0 = 0
  last : B n = t
  bound : ∀ j, j < n → B j ≤ B (j+1) ∧ B (j+1) ≤ t
  room : ∀ j, j < n → X j ≤ N ∧ Y j ≤ N
  grow : ∀ j, j < n → Y j ≤ X j+(B (j+1)-B j)*d
  shift : ∀ j, j+1 < n → X (j+1) ≤ Y j

theorem layer_of_edges (pos : 0 < n)
    (head : R 0 ≤ W ∧ a ∣ W-R 0)
    (each : ∀ j, j < n → L j ≤ R j)
    (more : ∀ j, j+1 < n → R (j+1) ≤ L j ∧ a ∣ L j-R (j+1))
    (endPt : ∀ j, j+1 = n → a ∣ L j) : Layer a n W R L := by
  induction n generalizing W R L with
  | zero => omega
  | succ n ih =>
    rw [Layer]
    refine ⟨head.1,each _ pos,head.2,?_⟩
    cases n with
    | zero => exact endPt 0 rfl
    | succ n =>
      apply ih (by omega) (more 0 (by omega))
      · intro j hj
        exact each (j+1) (by omega)
      · intro j hj
        exact more (j+1) (by omega)
      · intro j hj
        exact endPt (j+1) (by omega)

private theorem sub_edge {p u x y : ℕ} (h : x ≤ y) :
    p+x*u ≤ p+y*u ∧ u ∣ p+y*u-(p+x*u) := by
  rw [Nat.add_sub_add_left]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right u h) p,
    Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)⟩

theorem Row.inside (r : Row a b d t n N B X Y) (j : ℕ) (hj : j<n) :
    left a b t B Y j ≤ right a b t B X j := by
  obtain ⟨l,h⟩ := r.bound j hj
  have u := Nat.mul_le_mul_right a (r.grow j hj)
  rw [Nat.add_mul,Nat.mul_assoc] at u
  have m := Nat.mul_le_mul_left (B (j+1)-B j) (show d*a≤b by have := r.side;omega)
  have eq : (t-B j)*b = (t-B (j+1))*b+(B (j+1)-B j)*b := by
    rw [← Nat.add_mul,show t-B (j+1)+(B (j+1)-B j)=t-B j by omega]
  unfold left right
  omega

/-- The geometric tests used by one layer with arbitrary long side.
A separate arithmetic argument establishes the inequality at each gap. -/
structure SpanRow (a b t n N : ℕ) (B X Y : ℕ → ℕ) : Prop where
  start : B 0 = 0
  last : B n = t
  bound : ∀ j, j < n → B j ≤ B (j+1) ∧ B (j+1) ≤ t
  room : ∀ j, j < n → X j ≤ N ∧ Y j ≤ N
  inside : ∀ j, j < n → left a b t B Y j ≤ right a b t B X j
  shift : ∀ j, j+1 < n → X (j+1) ≤ Y j

theorem SpanRow.layer (r : SpanRow a b t n N B X Y) (pos : 0<n) :
    Layer a n (t*b+N*a) (right a b t B X) (left a b t B Y) := by
  apply layer_of_edges pos _ r.inside
  · intro j hj
    exact sub_edge (r.shift j hj)
  · intro j hj
    simp only [left,hj,r.last,Nat.sub_self,zero_mul,zero_add]
    exact dvd_mul_left _ _
  · simp only [right,r.start,Nat.sub_zero]
    exact sub_edge (r.room _ pos).1

theorem SpanRow.loss (r : SpanRow a b t n N B X Y) :
    waste n (right a b t B X) (left a b t B Y) + total n Y*a =
      t*b + total n X*a := by
  let f (j : ℕ) := B j*b
  have shift : (∑ j ∈ range n, f (j+1))+f 0 =
      (∑ j ∈ range n, f j)+f n :=
    (sum_range_succ' f n).symm.trans (sum_range_succ f n)
  have e := sum_congr (s₁:=range n) (s₂:=range n) rfl (fun j hj =>
    show right a b t B X j-left a b t B Y j + Y j*a + f j =
      f (j+1)+X j*a from by
      have hi := mem_range.mp hj
      obtain ⟨l,h⟩ := r.bound j hi
      have less : B j ≤ t := l.trans h
      have e1 := congrArg (· * b) (Nat.sub_add_cancel less)
      have e2 := congrArg (· * b) (Nat.sub_add_cancel h)
      have e3 := Nat.sub_add_cancel (r.inside j hi)
      simp only [right,left,Nat.add_mul] at e1 e2 e3
      unfold right left
      dsimp [f]
      omega)
  simp only [sum_add_distrib,← sum_mul] at e
  have u : f 0 = 0 := by simp [f,r.start]
  have v : f n = t*b := by simp [f,r.last]
  unfold waste total
  omega

theorem SpanRow.join {C : ℕ → ℕ}
    (r : SpanRow a b t n N B X Y)
    (step : ∀ j, j<n → C j ≤ B (j+1)) :
    GridStep b n (left a b t B Y) (right a b t C Y) := by
  intro j hj
  have u := step j hj
  have k := (r.bound j hj).2
  have le : t-B (j+1) ≤ t-C j := by omega
  unfold right left
  rw [Nat.add_sub_add_right]
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_right b le) _,
    Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)⟩

theorem Row.span (r : Row a b d t n N B X Y) : SpanRow a b t n N B X Y :=
  ⟨r.start,r.last,r.bound,r.room,r.inside,r.shift⟩

theorem Row.layer (r : Row a b d t n N B X Y) (pos : 0<n) :
    Layer a n (t*b+N*a) (right a b t B X) (left a b t B Y) :=
  r.span.layer pos

theorem Row.loss (r : Row a b d t n N B X Y) :
    waste n (right a b t B X) (left a b t B Y) + total n Y*a =
      t*b + total n X*a :=
  r.span.loss

theorem Row.join {C : ℕ → ℕ}
    (r : Row a b d t n N B X Y)
    (step : ∀ j, j<n → C j ≤ B (j+1)) :
    GridStep b n (left a b t B Y) (right a b t C Y) :=
  r.span.join step

#print axioms Row.layer
#print axioms Row.loss
end PalletLoading.Staggered
