import SupportBound
import PaperScale

/-! Two simultaneous one-dimensional profiles. A direction is a pair
of lengths. The two labels are retained even when their values agree.
The support value is the least sufficient new wall. -/
namespace PalletLoading.Least
open AxisChange

structure Dir where
  x : ℕ
  y : ℕ
  deriving DecidableEq, Repr

def blend (u v : Dir) (s t : ℕ) : Dir :=
  ⟨s*u.x+t*v.x,s*u.y+t*v.y⟩

def mid (u v : Dir) : Dir := ⟨u.x+v.x,u.y+v.y⟩

def multiple (u : Dir) (s : ℕ) : Dir := ⟨s*u.x,s*u.y⟩

def value (u : Dir) (i j : ℕ) := i*u.x+j*u.y

def Positive (u : Dir) := 0 < u.x ∧ 0 < u.y

/-- Unit determinant with both columns ordered from left to right. -/
def Neighbors (u v : Dir) : Prop := u.x*v.y = u.y*v.x+1

structure Instance where
  W : ℕ
  H : ℕ
  sides : Dir
  deriving DecidableEq, Repr

def Instance.Ok (I : Instance) := Positive I.sides

def Instance.Packs (I : Instance) (n : ℕ) :=
  RealPacks I.W I.H I.sides.x I.sides.y n

def Same (u v : Dir) (S T : ℕ) : Prop :=
  ∀ i j, value u i j ≤ S ↔ value v i j ≤ T

def Identical (I J : Instance) : Prop :=
  Same I.sides J.sides I.W J.W ∧ Same I.sides J.sides I.H J.H

def Permitted (I : Instance) (u : Dir) : Prop :=
  Positive u ∧ ∃ A B, Identical I ⟨A,B,u⟩

def wall (u v : Dir) (S : ℕ) := liftAt u.x u.y v.x v.y S

def tight (I : Instance) (z : Dir) : Instance :=
  ⟨wall I.sides z I.W,wall I.sides z I.H,z⟩

variable {u v z p r : Dir} {S T U s t n : ℕ} {I J : Instance}

theorem value_blend (u v : Dir) (s t i j : ℕ) :
    value (blend u v s t) i j = s * value u i j + t * value v i j := by
  unfold value blend
  dsimp only
  ring

theorem value_scale (u : Dir) (s i j : ℕ) :
    value (multiple u s) i j = value u i j * s := by
  unfold value multiple
  dsimp only
  ring

theorem Same.swap (e : Same u v S T) : Same v u T S := fun i j => (e i j).symm

theorem Same.fit (e : Same u v S T) : FitsInto S u.x u.y T v.x v.y :=
  fun i j => (e i j).mp

theorem Identical.profiles (ok : Identical I J) :
    Paper.SameProfiles I.W I.H I.sides.x I.sides.y J.W J.H J.sides.x J.sides.y := ok

theorem Identical.equivalent (e : Identical I J) (pos : I.Ok) (other : J.Ok) (n : ℕ) :
    I.Packs n ↔ J.Packs n :=
  AxisChange.equivalent pos.1 pos.2 other.1 other.2 e.1 e.2

theorem Identical.swap (ok : Identical I J) : Identical J I :=
  ⟨ok.1.swap,ok.2.swap⟩

theorem Identical.permitted (e : Identical I J) (pos : J.Ok) : Permitted I J.sides :=
  ⟨pos,J.W,J.H,e⟩

theorem self (ok : I.Ok) : Permitted I I.sides :=
  ⟨ok,I.W,I.H,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem support {i j : ℕ} (pos : Positive u) (v : Dir) (hi : value u i j ≤ S) :
    value v i j ≤ wall u v S := members pos.1 pos.2 hi

theorem upper (u v : Dir) (h : ∀ i j, value u i j ≤ S → value v i j ≤ T) :
    wall u v S ≤ T := AxisChange.within h le_rfl

theorem attain (u v : Dir) (S : ℕ) :
    ∃ i j, value u i j ≤ S ∧ value v i j = wall u v S := by
  let F := ((Finset.range (S+1)) ×ˢ (Finset.range (S+1))).filter
    (fun z : ℕ × ℕ => z.1*u.x+z.2*u.y ≤ S)
  have mem : (0,0) ∈ F := by simp [F]
  obtain ⟨⟨i,j⟩,inside,e⟩ := Finset.exists_mem_eq_sup F ⟨_,mem⟩
    (fun z => z.1*v.x+z.2*v.y)
  exact ⟨i,j,(Finset.mem_filter.mp inside).2,e.symm⟩

theorem Same.tighten (e : Same u v S T) (pos : Positive u) :
    Same u v S (wall u v S) := by
  have m : wall u v S ≤ T := AxisChange.within e.fit le_rfl
  exact fun i j => ⟨support pos v,fun h => (e i j).mpr (h.trans m)⟩

theorem compact (pos : I.Ok) (good : Permitted I v) :
    Identical I (tight I v) := by
  obtain ⟨_,A,B,e⟩ := good
  exact ⟨e.1.tighten pos,e.2.tighten pos⟩

theorem Same.combine (l : Same u v S T) (r : Same u z S U) (hs : 0 < s) (ht : 0 < t) :
    Same u (blend v z s t) S (s*T+t*U) := by
  intro i j
  rw [value_blend]
  constructor
  · intro fit
    exact Nat.add_le_add (Nat.mul_le_mul_left s ((l i j).mp fit))
      (Nat.mul_le_mul_left t ((r i j).mp fit))
  · intro fit
    by_contra bad
    have left := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge (mt (l i j).mpr bad)) hs
    have right := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge (mt (r i j).mpr bad)) ht
    omega

theorem Permitted.combine (a : Permitted I u) (b : Permitted I v)
    (hs : 0 < s) (ht : 0 < t) : Permitted I (blend u v s t) := by
  obtain ⟨p,A,B,ea⟩ := a
  obtain ⟨_,C,D,eb⟩ := b
  exact ⟨⟨(Nat.mul_pos hs p.1).trans_le (Nat.le_add_right _ _),
    (Nat.mul_pos hs p.2).trans_le (Nat.le_add_right _ _)⟩,s*A+t*C,s*B+t*D,
    ea.1.combine eb.1 hs ht,ea.2.combine eb.2 hs ht⟩

theorem Same.divide (e : Same u (multiple v s) S T) (hs : 0 < s) :
    Same u v S (T/s) := by
  intro i j
  rw [Nat.le_div_iff_mul_le hs,← value_scale]
  exact e i j

theorem Permitted.divide (a : Permitted I (multiple u s)) :
    Permitted I u := by
  obtain ⟨p,A,B,e⟩ := a
  have hx := p.1
  have hy := p.2
  change 0 < s*u.x at hx
  change 0 < s*u.y at hy
  have hs := (Nat.pos_of_mul_pos_right hx)
  exact ⟨⟨Nat.pos_of_mul_pos_left hx,Nat.pos_of_mul_pos_left hy⟩,
    A/s,B/s,e.1.divide hs,e.2.divide hs⟩

/-- Common rescaling of the tile lengths and rounding of the walls do
not change the set of fitting pairs. -/
theorem rescale (I : Instance) (s : ℕ) (u : Dir) (hs : 0 < s)
    (eq : I.sides = multiple u s) :
    Identical I ⟨I.W/s,I.H/s,u⟩ := by
  constructor <;> intro i j <;> rw [eq,value_scale] <;>
    exact (Nat.le_div_iff_mul_le hs).symm

def primitive (I : Instance) : Instance :=
  let d := I.sides.x.gcd I.sides.y
  ⟨I.W/d,I.H/d,⟨I.sides.x/d,I.sides.y/d⟩⟩

theorem primitive_spec (h : I.Ok) :
    (primitive I).Ok ∧ Identical I (primitive I) ∧
    (primitive I).sides.x.Coprime (primitive I).sides.y := by
  have pos := Nat.gcd_pos_of_pos_left I.sides.y h.1
  have hx := Nat.gcd_dvd_left I.sides.x I.sides.y
  have hy := Nat.gcd_dvd_right I.sides.x I.sides.y
  refine ⟨⟨Nat.div_pos (Nat.le_of_dvd h.1 hx) pos,
    Nat.div_pos (Nat.le_of_dvd h.2 hy) pos⟩,?_,Nat.coprime_div_gcd_div_gcd pos⟩
  let d := I.sides.x.gcd I.sides.y
  exact rescale I d (primitive I).sides pos (by
    dsimp [primitive,multiple,d]
    rw [Nat.mul_div_cancel' hx,Nat.mul_div_cancel' hy])

theorem Identical.trans {L : Instance} (e : Identical I J) (f : Identical J L) :
    Identical I L :=
  ⟨fun i j => (e.1 i j).trans (f.1 i j),fun i j => (e.2 i j).trans (f.2 i j)⟩

end PalletLoading.Least
