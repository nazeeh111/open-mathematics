import Comparison.SecantWall
import Comparison.FromClock

/-! An entire row of the certificate, with the charge and both
neighboring profiles identified before invoking the comparison. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
set_option maxHeartbeats 6400000
set_option maxRecDepth 7300

structure Parcel where
  root : ℤ
  wall : List Block
  cuts : List Ticket

def Parcel.good (a : Parcel) (g : Grid) (q fee t B : ℤ) (X L R : List Block) :=
  decide (0 < q) && chain g.Y 0 0 L && chain g.Y 0 0 R && chain g.Y 0 (-(q*fee)) a.wall &&
  sync g q fee X a.wall L R &&
  stripe g t B a.root q X a.wall a.cuts

variable {g : Grid} {q fee t B : ℤ} {X L R : List Block} {a : Parcel} {k m : ℕ}

theorem Units.ep (u : Units g) : (0:ℝ) < g.E := by
  unfold Grid.E
  push_cast
  exact mul_pos (mul_pos (by norm_num) u.yp) u.sp

noncomputable def tariff (g : Grid) (k m : ℕ) :=
  Support.price k m g.j 1 (g.μ/g.S)

structure Budget (g : Grid) (k m : ℕ) : Prop where
  size : Units g
  fixed : (g.K:ℝ)=(k:ℝ)+1
  power : ((g.n+1:ℕ):ℝ) ≤ g.P
  least : (g.P:ℝ) ≤ (m:ℝ)+2

theorem Parcel.station (s : Units g) (h : a.good g q fee t B X L R = true) :
    Station (g.n+1) g.j g.K g.P 1 (g.μ/g.S) (B/g.E) (t/g.T)
      (func g X) (gradient g q fee L R) := by
  simp only [Parcel.good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨p,l⟩,r⟩,v⟩,e⟩,h⟩ := h
  have c : chain g.Y 0 0 X = true := by
    simp only [stripe,Bool.and_eq_true] at h
    exact h.1.1.1
  have y := check_parent s h (walls s p c l r v e)
  rw [show (g.E:ℝ)=2*g.Y*g.S by unfold Grid.E;push_cast;rfl]
  exact y

theorem Parcel.frame (s : Budget g k m) (h : a.good g q fee t B X L R = true) :
    Frame m (tariff g k m) ((B:ℝ)/g.E) (t/g.T) (func g X) (gradient g q fee L R) := by
  have b := Parcel.station s.size h
  rw [s.fixed] at b
  have u := b.all zero_lt_one (by omega) s.power s.least
  simpa only [div_one,tariff] using u

#print axioms Parcel.frame
end Prophet58.Encounter.Wait.Integer
