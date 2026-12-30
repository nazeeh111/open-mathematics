import GridCertificate

/-! A certificate for all instances at once. Coordinates, grid sizes and
counts have the form c + u*x + v*y + w*x*y on two nonnegative parameters.
Coordinate comparisons use coefficientwise inequalities. -/
namespace PalletLoading.Central
open Lines Grids

structure Coeff where
  c : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  deriving DecidableEq, Repr

def b (x : ℕ) := 59+19*x
def width : Coeff := ⟨7522,2432,1121,361⟩
def height : Coeff := ⟨878,285,0,0⟩

namespace Coeff

def val (p : Coeff) (x y : ℕ) := p.c+p.u*x+p.v*y+p.w*x*y
def add (p q : Coeff) : Coeff := ⟨p.c+q.c,p.u+q.u,p.v+q.v,p.w+q.w⟩
def mul (p : Coeff) (m : ℕ) : Coeff := ⟨p.c*m,p.u*m,p.v*m,p.w*m⟩
def blend (i j r s : ℕ) : Coeff := ⟨i*r,j*r,i*s,j*s⟩
def below (p q : Coeff) : Bool := decide (p.c≤q.c ∧ p.u≤q.u ∧ p.v≤q.v ∧ p.w≤q.w)

theorem add_val (p q : Coeff) (x y : ℕ) :
    (p.add q).val x y=p.val x y+q.val x y := by
  unfold add val
  dsimp only
  ring

theorem mul_val (p : Coeff) (m x y : ℕ) :
    (p.mul m).val x y=p.val x y*m := by
  unfold mul val
  dsimp only
  ring

theorem blend_val (i j r s x y : ℕ) :
    (blend i j r s).val x y=(i+j*x)*(r+s*y) := by
  unfold val blend
  dsimp only
  ring

theorem le {p q : Coeff} (h : p.below q=true) (x y : ℕ) :
    p.val x y≤q.val x y := by
  rw [below,decide_eq_true_eq] at h
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.1
    (Nat.mul_le_mul_right x h.2.1)) (Nat.mul_le_mul_right y h.2.2.1))
    (Nat.mul_le_mul_right y (Nat.mul_le_mul_right x h.2.2.2))

end Coeff

/-- A vertical tile has width 19 and height b. The number of rows is r+s*x.
A horizontal tile has width b and height 19. -/
structure Piece where
  vertical : Bool
  left : Coeff
  bottom : Coeff
  cols : Coeff
  r : ℕ
  s : ℕ
  deriving Repr

namespace Piece
open Coeff

def rows (p : Piece) (x : ℕ) := p.r+p.s*x
def tileW (p : Piece) (x : ℕ) := if p.vertical then 19 else b x
def tileH (p : Piece) (x : ℕ) := if p.vertical then b x else 19
def rect (p : Piece) (x y : ℕ) : Box :=
  ⟨p.left.val x y,p.bottom.val x y,p.cols.val x y*p.tileW x,p.rows x*p.tileH x⟩

def across (p : Piece) : Coeff :=
  if p.vertical then p.cols.mul 19 else blend 59 19 p.cols.c p.cols.v
def up (p : Piece) : Coeff :=
  if p.vertical then blend 59 19 p.r 0 else blend p.r p.s 19 0
def right (p : Piece) := p.left.add p.across
def top (p : Piece) := p.bottom.add p.up
def count (p : Piece) : Coeff :=
  if p.vertical then p.cols.mul p.r else blend p.r p.s p.cols.c p.cols.v

def ready (p : Piece) : Bool :=
  decide (0<p.cols.c ∧ 0<p.r ∧ (if p.vertical then p.s=0 else p.cols.u=0 ∧ p.cols.w=0))
def inside (p : Piece) := p.right.below width && p.top.below height
def clear (p q : Piece) :=
  p.right.below q.left || q.right.below p.left || p.top.below q.bottom || q.top.below p.bottom

variable {p q : Piece}

theorem eval (h : p.ready=true) (x y : ℕ) :
    p.across.val x y=(p.rect x y).w ∧
    p.up.val x y=(p.rect x y).h ∧
    p.count.val x y=p.cols.val x y*p.rows x := by
  rw [ready,decide_eq_true_eq] at h
  cases t : p.vertical
  · simp only [t,Bool.false_eq_true,if_false] at h
    have e : p.cols.val x y=p.cols.c+p.cols.v*y := by
      simp [val,h.2.2.1,h.2.2.2]
    simp only [across,up,count,rect,tileW,tileH,rows,t,Bool.false_eq_true,if_false,
      blend_val,e,b,mul_zero,add_zero,mul_comm,and_self]
  · simp only [t,if_true] at h
    simp only [across,up,count,rect,tileW,tileH,rows,t,if_true,mul_val,blend_val,h.2.2,
      b,mul_zero,add_zero,mul_comm,and_self]

theorem positive (h : p.ready=true) (x y : ℕ) :
    0<p.cols.val x y ∧ 0<p.rows x := by
  rw [ready,decide_eq_true_eq] at h
  unfold val rows
  omega

theorem tile (p : Piece) (x : ℕ) :
    (p.tileW x=19 ∧ p.tileH x=b x) ∨ (p.tileW x=b x ∧ p.tileH x=19) := by
  cases t : p.vertical <;> simp [tileW,tileH,t]

theorem aligned (p : Piece) (x y : ℕ) : Aligned 19 (b x) (p.rect x y) := by
  unfold Aligned rect
  dsimp only
  rcases p.tile x with ⟨f,g⟩|⟨f,g⟩
  · rw [f,g]
    exact Or.inl ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩
  · rw [f,g]
    exact Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩

theorem area (h : p.ready=true) (x y : ℕ) :
    (p.rect x y).w*(p.rect x y).h=p.count.val x y*(19*b x) := by
  rw [(eval h x y).2.2]
  unfold rect
  dsimp only
  rcases p.tile x with ⟨f,g⟩|⟨f,g⟩ <;> rw [f,g] <;> ring

theorem within (h : p.ready=true) (k : p.inside=true) (x y : ℕ) :
    Within (width.val x y) (height.val x y) (p.rect x y) := by
  obtain ⟨f,g⟩ := Bool.and_eq_true _ _ |>.mp k
  have a := Coeff.le f x y
  have c := Coeff.le g x y
  rw [right,add_val,(eval h x y).1] at a
  rw [top,add_val,(eval h x y).2.1] at c
  exact ⟨a,c⟩

theorem apart (h : p.ready=true) (k : q.ready=true) (m : p.clear q=true) (x y : ℕ) :
    Apart (p.rect x y) (q.rect x y) := by
  simp only [clear,Bool.or_eq_true] at m
  rcases m with ((f|f)|f)|f
  · have e := Coeff.le f x y
    rw [right,add_val,(eval h x y).1] at e
    exact Or.inl e
  · have e := Coeff.le f x y
    rw [right,add_val,(eval k x y).1] at e
    exact Or.inr (Or.inl e)
  · have e := Coeff.le f x y
    rw [top,add_val,(eval h x y).2.1] at e
    exact Or.inr (Or.inr (Or.inl e))
  · have e := Coeff.le f x y
    rw [top,add_val,(eval k x y).2.1] at e
    exact Or.inr (Or.inr (Or.inr e))

#print axioms eval
#print axioms area
#print axioms within
#print axioms apart
end Piece
end PalletLoading.Central
