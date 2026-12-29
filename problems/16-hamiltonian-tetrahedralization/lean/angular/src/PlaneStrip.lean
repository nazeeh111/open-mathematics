import PlaneFan
import PlaneExtreme

/-!
# One old side and an arbitrary number of actual columns

The ordered poles are shared by all columns. For an unexpanded side they
are the tips of the two actual incident triangles. For a strip they are
the two old poles. A column is changeable when its diagonals cross.
Alignment at an intermediate site gives the second kind of change.
-/

noncomputable section
open scoped Classical
namespace PlaneCharge

structure Strip where
  src : Point
  dst : Point
  a : Point
  b : Point
  inner : List Point

/-- All unexpanded column bases in their order. -/
def links (x : Point) : List Point → Point → List (Point × Point)
  | [], y => [(x,y)]
  | z::zs, y => (x,z) :: links z zs y

def Oriented (a b x : Point) (zs : List Point) (y : Point) : Prop :=
  ∀ v ∈ links x zs y, Side v.1 v.2 a b

def Movable (a b x : Point) (zs : List Point) (y : Point) : Prop :=
  (∃ v ∈ links x zs y, Cross v.1 v.2 a b) ∨
    ∃ z ∈ zs, z ∈ openSegment ℝ a b

variable {x y a b z : Point} {zs : List Point}

theorem Oriented.first (h : Oriented a b x zs y) :
    Side x (zs.headD y) a b := by
  cases zs with
  | nil => exact h (x,y) (List.mem_cons_self)
  | cons p ps => exact h (x,p) (List.mem_cons_self)

theorem Oriented.tail (h : Oriented a b x (z::zs) y) : Oriented a b z zs y :=
  fun v hv => h v (List.mem_cons_of_mem _ hv)

theorem Oriented.last (h : Oriented a b x zs y) :
    Side y (zs.getLastD x) b a := by
  induction zs generalizing x with
  | nil => exact h.first.reverse
  | cons p ps ih =>
    rw [List.getLastD_cons]
    exact ih h.tail

/-- If the first blocked base is charged to its right endpoint, so is
every following base. The obstruction to passing on this conclusion is
exactly an alignment, which makes the strip available. -/
theorem Oriented.pass (h : Oriented a b x zs y) (unavailable : ¬ Movable a b x zs y)
    (negative : area x a b < 0) : 0 ≤ area y b a := by
  induction zs generalizing x with
  | nil =>
    have no : ¬ Cross x y a b := fun eq =>
      unavailable (.inl ⟨(x,y),List.mem_cons_self,eq⟩)
    exact (h.first.blocked no).resolve_left (not_le_of_gt negative)
  | cons u us ih =>
    have no : ¬ Cross x u a b := fun eq =>
      unavailable (.inl ⟨(x,u),List.mem_cons_self,eq⟩)
    have onward := (h.first.blocked no).resolve_left (not_le_of_gt negative)
    change 0 ≤ area u b a at onward
    rw [flip u a b] at onward
    have strict : area u a b < 0 := by
      apply lt_of_le_of_ne (neg_nonneg.mp onward)
      intro eq
      exact unavailable (.inr ⟨u,List.mem_cons_self,h.tail.first.aligned eq⟩)
    refine ih h.tail ?_ strict
    rintro (⟨v,hv,change⟩ | ⟨v,hv,align⟩)
    · exact unavailable (.inl ⟨v,List.mem_cons_of_mem _ hv,change⟩)
    · exact unavailable (.inr ⟨v,List.mem_cons_of_mem _ hv,align⟩)

/-- No inserted site can be a strict linear maximum in a set containing
its two neighboring bases and its two pole sites. This also covers
perfectly collinear triples, without a genericity assumption. -/
theorem Oriented.inside {S : Finset Point} (h : Oriented a b x zs y)
    (hs : x ∈ S) (ht : y ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (all : ∀ u ∈ zs, u ∈ S) (member : z ∈ zs) : ¬ Peak S z := by
  induction zs generalizing x with
  | nil => cases member
  | cons u us ih =>
    have hu := all u List.mem_cons_self
    have rest (r) (hr : r ∈ us) := all r (List.mem_cons_of_mem _ hr)
    rcases List.mem_cons.mp member with e | more
    · subst u
      rintro ⟨L,high⟩
      have prev : Side z x b a := h.first.reverse
      have following := h.tail.first
      obtain ⟨zx,zb,za,_⟩ := prev.different
      have ltA := high a ha za.symm
      have ltB := high b hb zb.symm
      rcases le_total 0 (area z a b) with pos | neg
      · have neighbor : us.headD y ∈ S := by
          cases us with
          | nil => exact ht
          | cons u us => exact rest u List.mem_cons_self
        exact following.no_peak pos L
          (high _ neighbor following.different.1.symm) ltA ltB
      · exact prev.no_peak (by rw [flip z a b]; exact neg_nonneg.mpr neg)
          L (high _ hs zx.symm) ltB ltA
    · exact ih h.tail hu rest more

namespace Strip

def endAt (R : Strip) (q : Bool) : Point := if q then R.dst else R.src

def spoke (R : Strip) (q : Bool) : Spoke :=
  if q then ⟨R.inner.getLastD R.src,R.b,R.a⟩ else ⟨R.inner.headD R.dst,R.a,R.b⟩

def Valid (R : Strip) := Oriented R.a R.b R.src R.inner R.dst

def CanChange (R : Strip) := Movable R.a R.b R.src R.inner R.dst

/-- On a straight unexpanded old side availability is the open-diagonal
test. The two poles here may be actual tips of neighboring expansions. -/
theorem single (R : Strip) (one : R.inner = []) :
    R.CanChange ↔ Cross R.src R.dst R.a R.b := by
  simp [CanChange,Movable,one,links]

def pay (R : Strip) : Bool := decide (area R.src R.a R.b < 0)

theorem end_side {R : Strip} (valid : R.Valid) (q : Bool) :
    Side (R.endAt q) (R.spoke q).tip (R.spoke q).left (R.spoke q).right := by
  cases q
  · exact Oriented.first valid
  · exact Oriented.last valid

theorem pays {R : Strip} (valid : R.Valid) (bad : ¬R.CanChange) :
    Charged (R.endAt R.pay) (R.spoke R.pay) := by
  by_cases neg : area R.src R.a R.b < 0
  · rw [show R.pay = true from decide_eq_true neg]
    exact Oriented.pass valid bad neg
  · rw [show R.pay = false from decide_eq_false neg]
    exact le_of_not_gt neg

theorem tip_mem {R : Strip} {S : Finset Point} (first : R.src ∈ S) (last : R.dst ∈ S)
    (inside : ∀ z ∈ R.inner, z ∈ S) (q : Bool) : (R.spoke q).tip ∈ S := by
  cases q
  · change R.inner.headD R.dst ∈ S
    cases e : R.inner with
    | nil => exact last
    | cons u us => exact inside u (by rw [e]; exact List.mem_cons_self)
  · change R.inner.getLastD R.src ∈ S
    suffices ∀ l : List Point, (∀ z ∈ l, z ∈ S) → ∀ x ∈ S, l.getLastD x ∈ S from
      this R.inner inside R.src first
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons u us ih =>
      intro all x _
      rw [List.getLastD_cons]
      exact ih (fun z hz => all z (List.mem_cons_of_mem _ hz)) u (all u List.mem_cons_self)

end Strip

#print axioms Oriented.pass
#print axioms Oriented.inside
#print axioms Strip.pays

end PlaneCharge
