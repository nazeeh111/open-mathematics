import RankCharge
import PairCalibration
import MorganTunnels

namespace Morgan.Bank
open Sweep Arches Comb ThreeRows.Rectangles

def direct (r : Layers) (v : Strip) : Board where
  x i := r ⟨0,i⟩
  y i := r ⟨1,i⟩
  s := v

variable {m : Sheet} {v : Strip} {r : Layers} {i j k : Nat}

theorem apart_of {a b x y u z w l : Point} {p : Nat}
    (t : Valid m r) (h : Edge m u z p) (f : Edge m w l p)
    (A : u = a ∧ z = b ∨ u = b ∧ z = a)
    (B : w = x ∧ l = y ∨ w = y ∧ l = x)
    (e : r a ≠ r x) (e' : r a ≠ r y) (d : r b ≠ r x) (d' : r b ≠ r y) :
    Apart (r a) (r b) (r x) (r y) := by
  have a1 := t.rises _ _ _ h
  have a2 := t.rises _ _ _ f
  have a3 := t.pages _ _ _ _ _ h f
  have a4 := t.pages _ _ _ _ _ f h
  rcases A with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Apart inside <;> omega

theorem ends_of (a b : Point) (u : Bool) :
    early a b u=a ∧ late a b u=b ∨ early a b u=b ∧ late a b u=a := by
  cases u <;> simp [early,late]

theorem off (g : Agrees m v) (t : Valid m r) {a b : Nat}
    (x : a < 2) (y : b < 2) (hi : i < v.n) (hj : j < v.n) (ne : i ≠ j) :
    r ⟨a,i⟩ ≠ r ⟨b,j⟩ := by
  intro h
  exact ne (congrArg Point.col (t.unique _ _ ⟨by rw [g.rows]; exact x,by rw [g.cols]; exact hi⟩
    ⟨by rw [g.rows]; exact y,by rw [g.cols]; exact hj⟩ h))

theorem wall_face (g : Agrees m v) (t : Valid m r) (hi : i < v.n) :
    (direct r v).face i = !(m.south 0 i) := by
  have h := t.rises _ _ _ (.down (r:=0) (c:=i) (by rw [g.rows]; decide) (by rwa [g.cols]))
  cases e : m.south 0 i <;> simp [e,early,late] at h <;> simp [direct,Board.face,h] <;> omega

theorem ends_order (g : Agrees m v) (t : Valid m r) (hi : i < v.n) :
    Tunnels.lo (r ⟨0,i⟩) (r ⟨1,i⟩) (m.south 0 i) < Tunnels.hi (r ⟨0,i⟩) (r ⟨1,i⟩) (m.south 0 i) := by
  have a := t.rises _ _ _ (.down (r:=0) (c:=i) (by rw [g.rows]; decide) (by rwa [g.cols]))
  cases e : m.south 0 i <;> simpa [early,late,e,Tunnels.lo,Tunnels.hi] using a

private theorem charge_step (a b c d : Nat) (u w z y p q h : Bool)
    (f : Tunnels.four a b c d u w z y)
    (l : Tunnels.lo a b u < Tunnels.hi a b u)
    (r : Tunnels.lo c d w < Tunnels.hi c d w)
    (ch : w = if p=q then !u else u)
    (turn : h = (z == u)) :
    (if q then (0:Int) else 1) +
      2 * ((if p = (!u) then (1:Int) else -1)*(bit c a - bit d a)) =
        (if p then (0:Int) else 1) + riseOf (glyph true p q h) := by
  subst w; subst h
  cases p <;> cases q <;> cases u <;> cases z <;>
    simp [Tunnels.four,Tunnels.hi,Tunnels.lo,bit,riseOf,glyph] at * <;>
    (repeat' split) <;> omega

theorem hinge (g : Agrees m v) (t : Valid m r) {a : Nat} (small : a < 2)
    (hk : k+1 < i) (hi : i+1 < v.n) (eq : k%2 = i%2) :
    Apart (r ⟨a,i⟩) (r ⟨a,i+1⟩) (r ⟨0,k⟩) (r ⟨0,k+1⟩) := by
  have s := Edge.across (m:=m) (r:=a) (c:=i) (by rwa [g.rows]) (by rwa [g.cols])
  have u := Edge.across (m:=m) (r:=0) (c:=k) (by rw [g.rows]; decide) (by rw [g.cols]; omega)
  rw [eq] at u
  apply apart_of t s u (ends_of ..) (ends_of ..) <;>
    exact off g t small (by decide) (by omega) (by omega) (by omega)

theorem direct_legal (g : Agrees m v) (t : Valid m r) : (direct r v).Legal := by
  constructor
  · intro i hi
    change i+1 < v.n at hi
    unfold Board.side
    rw [wall_face g t hi,wall_face g t (show i < v.n by omega),g.same i hi]
    change (if v.dir (i+1) = _ then _ else _) = -(if v.dir i = _ then _ else _)
    cases v.dir i <;> cases v.dir (i+1) <;> cases m.south 0 i <;> decide
  · intro i hi
    change i+1 < v.n at hi
    have f := Tunnels.adjacent t g.rows i (by rwa [g.cols])
    unfold Board.charges Board.side
    rw [wall_face g t (by omega)]
    exact charge_step _ _ _ _ _ _ _ _ _ _ _ f (ends_order g t (by omega)) (ends_order g t hi)
      (g.same i hi) (g.top i hi)
  intro i k hk hi eq
  change i+1 < v.n at hi
  apply exchange (hinge g t (a:=0) (by decide) hk hi eq) (hinge g t (a:=1) (by decide) hk hi eq) <;>
    exact off g t (by decide) (by decide) (by omega) (by omega) (by omega)

end Morgan.Bank
