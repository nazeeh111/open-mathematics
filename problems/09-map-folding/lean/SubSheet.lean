import RowExtension

/-! Restriction to a contiguous set of columns, in either direction.
The two pages for horizontal neighbors may be interchanged. -/
namespace Morgan.Bank
open ThreeRows.Rectangles

structure Interval (m : Sheet) (n : Nat) (f : Nat → Nat) : Prop where
  bounds : ∀ i, i<n → f i < m.width
  inject : ∀ i j, i<n → j<n → f i = f j → i=j
  close : ∀ i, i+1<n → f (i+1) = f i + 1 ∨ f i = f (i+1)+1
  parity : ∀ i j, i+1<n → j+1<n → i%2=j%2 →
    min (f i) (f (i+1))%2 = min (f j) (f (j+1))%2

def sub (m : Sheet) (n : Nat) (f : Nat → Nat) : Sheet where
  height := m.height
  width := n
  south r c := m.south r (f c)
  east r c := if f c < f (c+1) then m.east r (f c) else !m.east r (f (c+1))

def lift (f : Nat → Nat) (a : Point) := Point.mk a.row (f a.col)

variable {m : Sheet} {n k r i j : Nat} {f : Nat → Nat} {a b x y : Point}

theorem Interval.up (h : Interval m n f) (a : Inside (sub m n f) x) : Inside m (lift f x) :=
  ⟨a.1,h.bounds _ a.2⟩

inductive Kind (n : Nat) (f : Nat → Nat) : Nat → Nat → Prop where
  | hor {i} (h : i+1<n) : Kind n f (i%2) (min (f i) (f (i+1))%2)
  | vert {r : Nat} : Kind n f (2+r%2) (2+r%2)

theorem Kind.unique (h : Interval m n f) {p q t} (a : Kind n f p q)
    (b : Kind n f p t) : q=t := by
  generalize e : p = u at b
  cases a with
  | @hor i l =>
    cases b with
    | @hor j r => exact h.parity i j l r e
    | vert => omega
  | vert => cases b <;> omega

theorem Interval.edge (h : Interval m n f) (a : Edge (sub m n f) x y k) :
    ∃ p, Kind n f k p ∧ Edge m (lift f x) (lift f y) p := by
  cases a with
  | @down r c r1 c1 =>
    refine ⟨_,.vert (r:=r),?_⟩
    have t := Edge.down (m:=m) (r:=r) r1 (h.bounds c c1)
    change Edge m (lift f (early ⟨r,c⟩ ⟨r+1,c⟩ (m.south r (f c))))
      (lift f (late ⟨r,c⟩ ⟨r+1,c⟩ (m.south r (f c)))) _
    cases e : m.south r (f c) <;> simpa [early,late,e,lift] using t
  | @across r c r1 c1 =>
    change c+1<n at c1
    refine ⟨_,.hor c1,?_⟩
    have l := h.bounds c (by omega)
    have q := h.bounds (c+1) c1
    rcases h.close c c1 with e|e
    · have g := Edge.across (m:=m) (r:=r) (c:=f c) r1 (by omega)
      simp only [sub,e,Nat.lt_succ_self,if_true,Nat.min_eq_left (Nat.le_succ _)]
      cases v : m.east r (f c) <;> simpa [early,late,lift,v,e] using g
    have g := Edge.across (m:=m) (r:=r) (c:=f (c+1)) r1 (by omega)
    simp only [sub,e,if_neg (show ¬f (c+1)+1 < f (c+1) by omega),Nat.min_eq_right (Nat.le_succ _)]
    cases v : m.east r (f (c+1)) <;> simpa [early,late,lift,v,e] using g

theorem Interval.preserve (h : Interval m n f) {w : Layers}
    (v : Valid m w) : Valid (sub m n f) (w ∘ lift f) := by
  constructor
  · intro a b l r e
    have p := v.unique _ _ (h.up l) (h.up r) e
    have y := h.inject a.col b.col l.2 r.2 (congrArg Point.col p)
    have x := congrArg Point.row p
    change a.row=b.row at x
    cases a; cases b; simp_all
  · intro a b p e
    obtain ⟨_,_,g⟩ := h.edge e
    exact v.rises _ _ _ g
  intro a b c d p e t
  obtain ⟨_,l,g⟩ := h.edge e
  obtain ⟨_,r,q⟩ := h.edge t
  rw [l.unique h r] at g
  exact v.pages _ _ _ _ _ g q

theorem forwards (h : k < m.width) : Interval m (m.width-k) (fun j => k+j) := by
  constructor <;> intros <;> omega

theorem backwards (h : k < m.width) : Interval m (k+1) (fun j => k-j) := by
  constructor <;> intros <;> omega

end Morgan.Bank
