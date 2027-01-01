import LeastProfiles
import GridCertificate

/-! Grid-level transport uses the support map at the corner once.
Dimensions and counts refer to one full rectangular array of tiles.
Neither the definition of the map nor its proof iterates over a grid. -/
namespace PalletLoading.Least
open AxisChange Lines Grids

def OneWay (I J : Instance) : Prop :=
  FitsInto I.W I.sides.x I.sides.y J.W J.sides.x J.sides.y ∧
  FitsInto I.H I.sides.x I.sides.y J.H J.sides.x J.sides.y

structure Grid where
  x : ℕ
  y : ℕ
  cols : ℕ
  rows : ℕ
  first : Bool
  deriving DecidableEq, Repr

def Grid.width (g : Grid) (u : Dir) := size u.x u.y g.first
def Grid.height (g : Grid) (u : Dir) := size u.y u.x g.first

def block (u : Dir) (g : Grid) : Box :=
  ⟨g.x,g.y,g.cols*g.width u,g.rows*g.height u⟩

def move (u v : Dir) (g : Grid) : Grid :=
  {g with x := wall u v g.x, y := wall u v g.y}

def tileAt (u : Dir) (g : Grid) (i j : ℕ) : Box :=
  ⟨g.x+i*g.width u,g.y+j*g.height u,g.width u,g.height u⟩

structure Layout (I : Instance) {m : ℕ} (gs : Fin m → Grid) (n : ℕ) : Prop where
  inside : ∀ i, Within I.W I.H (block I.sides (gs i))
  apart : ∀ i j, i ≠ j → Apart (block I.sides (gs i)) (block I.sides (gs j))
  enough : n ≤ ∑ i, (gs i).cols*(gs i).rows

variable {u v : Dir} {I J : Instance} {m n i j k l x y : ℕ} {g q : Grid} {gs : Fin m → Grid}

theorem OneWay.of_same (same : Identical I J) : OneWay I J :=
  ⟨same.1.fit,same.2.fit⟩

theorem OneWay.of_tight (ok : I.Ok) (z : Dir) : OneWay I (tight I z) :=
  ⟨(Support.wall_iff ok.1 ok.2).mpr le_rfl,(Support.wall_iff ok.1 ok.2).mpr le_rfl⟩

private theorem horizontal (ok : Positive u) (g : Grid) (v : Dir)
    (h : g.x + g.cols*g.width u ≤ y) :
    (move u v g).x + (move u v g).cols*(move u v g).width v ≤ wall u v y := by
  cases flag : g.first with
  | true =>
    have e := extend (a:=u.x) (b:=u.y) (i:=g.cols) (j:=0) (c:=v.x) (d:=v.y)
      (x:=g.x) (y:=y) ok.1 ok.2 (by simpa [Grid.width,size,flag] using h)
    simpa [move,wall,Grid.width,size,flag] using e
  | false =>
    have e := extend (a:=u.x) (b:=u.y) (i:=0) (j:=g.cols) (c:=v.x) (d:=v.y)
      (x:=g.x) (y:=y) ok.1 ok.2 (by simpa [Grid.width,size,flag] using h)
    simpa [move,wall,Grid.width,size,flag] using e

private theorem vertical (ok : Positive u) (g : Grid) (v : Dir)
    (h : g.y + g.rows*g.height u ≤ y) :
    (move u v g).y + (move u v g).rows*(move u v g).height v ≤ wall u v y := by
  cases flag : g.first with
  | true =>
    have e := extend (a:=u.x) (b:=u.y) (i:=0) (j:=g.rows) (c:=v.x) (d:=v.y)
      (x:=g.y) (y:=y) ok.1 ok.2 (by simpa [Grid.height,size,flag] using h)
    simpa [move,wall,Grid.height,size,flag] using e
  | false =>
    have e := extend (a:=u.x) (b:=u.y) (i:=g.rows) (j:=0) (c:=v.x) (d:=v.y)
      (x:=g.y) (y:=y) ok.1 ok.2 (by simpa [Grid.height,size,flag] using h)
    simpa [move,wall,Grid.height,size,flag] using e

theorem separation (ok : Positive u)
    (e : Apart (block u g) (block u q)) :
    Apart (block v (move u v g)) (block v (move u v q)) :=
  e.imp (horizontal ok g v) (Or.imp (horizontal ok q v)
    (Or.imp (vertical ok g v) (vertical ok q v)))

theorem transport_grid (ok : I.Ok) (change : OneWay I J) (h : Layout I gs n) :
    Layout J (fun i => move I.sides J.sides (gs i)) n := by
  refine ⟨?_,fun i j ne => separation ok (h.apart i j ne),h.enough⟩
  intro i
  exact ⟨(horizontal ok (gs i) J.sides (h.inside i).1).trans (within change.1 le_rfl),
    (vertical ok (gs i) J.sides (h.inside i).2).trans (within change.2 le_rfl)⟩

theorem layout_sound (ok : I.Ok) (h : Layout I gs n) : I.Packs n := by
  have cert : Cert I.W I.H I.sides.x I.sides.y m (n*(I.sides.x*I.sides.y)) := by
    refine ⟨Fin m,inferInstance,fun i => block I.sides (gs i),
      (Fintype.card_fin _).le,?_,h.inside,h.apart,?_⟩
    · intro i
      cases flag : (gs i).first with
      | true =>
        apply Or.inl
        simp [block,Grid.width,Grid.height,size,flag]
      | false =>
        apply Or.inr
        simp [block,Grid.width,Grid.height,size,flag]
    · apply le_trans (Nat.mul_le_mul_right _ h.enough)
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      cases flag : (gs i).first <;>
        simp only [block,Grid.width,Grid.height,size,flag,Bool.false_eq_true,if_false,if_true] <;>
        exact le_of_eq (by ring)
  exact cert.sound ok.1 ok.2

theorem tile_inside (u : Dir) (g : Grid) (hi : i < g.cols) (hj : j < g.rows) :
    let z := tileAt u g i j
    let q := block u g
    q.x ≤ z.x ∧ q.y ≤ z.y ∧ z.x+z.w ≤ q.x+q.w ∧ z.y+z.h ≤ q.y+q.h := by
  have x := Nat.mul_le_mul_right (g.width u) hi
  have y := Nat.mul_le_mul_right (g.height u) hj
  rw [Nat.succ_mul] at x y
  simp only [block,tileAt]
  omega

theorem grid_preserves_indices (g : Grid) (u v : Dir) :
    let h := move u v g
    h.first = g.first ∧ h.cols = g.cols ∧ h.rows = g.rows ∧
    ∀ i j, i < h.cols → j < h.rows →
      let z := tileAt v h i j
      z.x = wall u v g.x + i*g.width v ∧ z.y = wall u v g.y + j*g.height v :=
  ⟨rfl,rfl,rfl,fun _ _ _ _ => ⟨rfl,rfl⟩⟩

end PalletLoading.Least
