import Counting

/-! The three-reflection identity and the six groups of endpoints.
    The word need not be periodic, geometric, or of finite support. -/
namespace Nets

abbrev Word := Int → Int
structure Span where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def Span.mid (z : Span) := z.a + z.b
def Span.meets (z t : Span) := z.a = t.a ∨ z.b = t.b
def defect (w : Word) (z : Span) (t : Int) := w t + w (z.mid-t)

structure Guard (w : Word) (u v0 d : Int) (z : Span) : Prop where
  left : u ≤ z.a
  ord : z.a ≤ z.b
  right : z.b ≤ v0+d
  lmax : z.a ≤ u+d
  rmin : v0 ≤ z.b
  endpair : w z.a + w z.b ≠ 0
  outside : ∀ j : Int, 0 < j → j ≤ 4*d → w (z.a-j) + w (z.b+j) = 0

variable {w : Word} {u v0 d : Int} {x y z t : Span}

theorem Guard.atStart (g : Guard w u v0 d x) : defect w x x.a ≠ 0 := by
  unfold defect Span.mid
  rw [show x.a+x.b-x.a=x.b by omega]
  exact g.endpair

theorem Guard.before (g : Guard w u v0 d x) {p : Int} (lo : u-2*d ≤ p) (lt : p<x.a) :
    defect w x p = 0 := by
  obtain ⟨l,h,r,lm,rm,_,ext⟩ := g
  have e := ext (x.a-p) (by omega) (by omega)
  rw [show x.a-(x.a-p)=p by omega, show x.b+(x.a-p)=x.mid-p by unfold Span.mid; omega] at e
  exact e

theorem Guard.midLo (g : Guard w u v0 d x) : u+v0 ≤ x.mid := by
  have := g.left
  have := g.rmin
  unfold Span.mid
  omega

theorem Guard.midHi (g : Guard w u v0 d x) : x.mid ≤ u+v0+2*d := by
  have := g.right
  have := g.lmax
  unfold Span.mid
  omega

theorem Guard.rigid (gx : Guard w u v0 d x) (gy : Guard w u v0 d y)
    (same : x.mid=y.mid) : x=y := by
  have lo := gx.left
  have hi := gy.left
  have p : 0 ≤ d := by have := gx.midLo; have := gx.midHi; omega
  rcases Int.lt_trichotomy x.a y.a with h|h|h
  · apply False.elim
    exact gx.atStart (by unfold defect; rw [same]; exact gy.before (by omega) h)
  · have k : x.b=y.b := by unfold Span.mid at same; omega
    cases x; cases y; simp_all
  · apply False.elim
    exact gy.atStart (by unfold defect; rw [← same]; exact gx.before (by omega) h)

theorem reflection_identity (w : Word) (x y z : Span) (p : Int) :
    defect w x (p-y.mid) - defect w x (p-z.mid) +
    (defect w y (p-z.mid) - defect w y (p-x.mid)) +
    (defect w z (p-x.mid) - defect w z (p-y.mid)) = 0 := by
  unfold defect
  rw [show y.mid-(p-x.mid)=x.mid-(p-y.mid) by omega,
      show z.mid-(p-x.mid)=x.mid-(p-z.mid) by omega,
      show z.mid-(p-y.mid)=y.mid-(p-z.mid) by omega]
  omega

theorem forcedLeft (gx : Guard w u v0 d x) (gy : Guard w u v0 d y) (gz : Guard w u v0 d z)
    (r : x.mid<y.mid) (s : y.mid<z.mid) (h : x.b ≠ y.b) (k : y.a ≠ z.a) :
    z.a = x.a+y.mid-x.mid := by
  have l := gx.left
  have m := gy.left
  have n := gz.left
  have d0 := gx.midLo
  have d1 := gy.midHi
  have d2 := gz.midHi
  have ne : x.a+y.mid ≠ y.a+x.mid := by unfold Span.mid; omega
  apply Classical.byContradiction
  intro bad
  have high : (x.a+y.mid < y.a+x.mid ∧ x.a+y.mid < z.a+x.mid) ∨
              (y.a+x.mid < x.a+y.mid ∧ y.a+x.mid < z.a+x.mid) ∨
              (z.a+x.mid < x.a+y.mid ∧ z.a+x.mid < y.a+x.mid) := by omega
  rcases high with a|a|a
  · let p := x.a+y.mid
    have q := reflection_identity w x y z p
    have pl : 2*u+v0 ≤ p := by unfold p; omega
    have pp : p=x.a+y.mid := rfl
    rw [gx.before (p:=p-z.mid) (by omega) (by omega),
        gy.before (p:=p-z.mid) (by omega) (by omega),
        gy.before (p:=p-x.mid) (by omega) (by omega),
        gz.before (p:=p-x.mid) (by omega) (by omega),
        gz.before (p:=p-y.mid) (by omega) (by omega),
        show p-y.mid=x.a by omega] at q
    exact gx.atStart (by omega)
  · let p := y.a+x.mid
    have q := reflection_identity w x y z p
    have pl : 2*u+v0 ≤ p := by unfold p; omega
    have pp : p=y.a+x.mid := rfl
    rw [gx.before (p:=p-y.mid) (by omega) (by omega),
        gx.before (p:=p-z.mid) (by omega) (by omega),
        gy.before (p:=p-z.mid) (by omega) (by omega),
        gz.before (p:=p-x.mid) (by omega) (by omega),
        gz.before (p:=p-y.mid) (by omega) (by omega),
        show p-x.mid=y.a by omega] at q
    exact gy.atStart (by omega)
  · let p := z.a+x.mid
    have q := reflection_identity w x y z p
    have pl : 2*u+v0 ≤ p := by unfold p; omega
    have pp : p=z.a+x.mid := rfl
    rw [gx.before (p:=p-y.mid) (by omega) (by omega),
        gx.before (p:=p-z.mid) (by omega) (by omega),
        gy.before (p:=p-z.mid) (by omega) (by omega),
        gy.before (p:=p-x.mid) (by omega) (by omega),
        gz.before (p:=p-y.mid) (by omega) (by omega),
        show p-x.mid=z.a by omega] at q
    exact gz.atStart (by omega)

end Nets
