import GridApprox
import GridStretch
import ResidueTable
import StretchWeights

/-! The two-axis extension and its exact waste formula. -/
namespace PalletLoading.Grids
open Finset Lines

variable {a b d E W H U V n : ℕ} {Z : Fin n → Box} {s : Bool} {f g : ℕ → ℕ}

/-- The new wall length after stretching, before restoring full strips. -/
def mid (b d W U : ℕ) := W/b*d + U%d

theorem AxisLift.filled (p : AxisLift a E b d W U)
    (f : Fill a b W) (hb : 0<b) (hd : 0<d) : Fill a d (mid b d W U) := by
  obtain ⟨i,j,h⟩ := f
  have jle : j ≤ W/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have l := p.hi
  have r := p.lo
  have v := Nat.mod_lt W hb
  have u := Nat.mod_lt U hd
  have hi := l.1
  have lo := r.1
  have step : b≤d := by omega
  have x : a ∣ U%d-W%b := (Nat.modEq_iff_dvd' hi).mp l.2.1
  have y : a ∣ (d-U%d)-(b-W%b) := (Nat.modEq_iff_dvd' lo).mp r.2.1
  have z : a ∣ d-b := by
    have sum := Nat.dvd_add x y
    rwa [show U%d-W%b+(d-U%d-(b-W%b))=d-b by omega] at sum
  obtain ⟨k,hk⟩ := x
  obtain ⟨m,hm⟩ := z
  refine ⟨i+(W/b-j)*m+k,j,?_⟩
  have L : U%d = W%b+a*k := by omega
  have D : d = b+a*m := by omega
  have sw : W/b = (W/b-j)+j := (Nat.sub_add_cancel jle).symm
  have eq := Nat.div_add_mod W b
  unfold mid
  rw [L,D]
  have shift := congrArg (·*(a*m)) sw
  dsimp only at shift
  linarith only [shift,eq,h]

theorem AxisLift.finish (p : AxisLift a E b d W U) :
    ∃ l, U=mid b d W U + l*(a*d) := by
  obtain ⟨l,h⟩ := (Nat.modEq_iff_dvd' p.quo).mp
    (show W/b ≡ U/d [MOD a] from p.modQ)
  have e : U/d = W/b+a*l := by have := p.quo; omega
  refine ⟨l,?_⟩
  have eu := Nat.div_add_mod U d
  rw [e] at eu
  unfold mid
  linarith only [eu]

/-- A certificate for the larger instance obtained from any old packing.
Only the existence of the specified additive decomposition is required. -/
theorem lift (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (gZ : Good Z W H a b) (fw : Fill a b W) (fh : Fill a b H)
    (tf : Table (missing Z W H) b (W%b) (H%b) s f g)
    (e : E=(∑ i ∈ range b, f i) + ∑ j ∈ range b, g j)
    (x : AxisLift a E b d W U) (y : AxisLift a E b d H V) :
    Cert U V a d (n+4) (U*V - wasteValue s U V d E) := by
  have hw := (Nat.mod_lt W hb).le
  have hh := (Nat.mod_lt H hb).le
  have hu := (Nat.mod_lt U hd).le
  have hv := (Nat.mod_lt V hd).le
  obtain ⟨u,up,fu,ud,ur⟩ := choose_weights f (show ∑ i ∈ range b, f i ≤ E by omega)
    hw hu x.hi x.lo
  obtain ⟨v,vp,gv,vd,vt⟩ := choose_weights g (show ∑ j ∈ range b, g j ≤ E by omega)
    hh hv y.hi y.lo
  have geom := stretch_geometry ha hb gZ up vp ud vd
  have m := weight_formula tf hb u v fu gv
  rw [indicator_eval hw,indicator_eval hh,ud,vd,ur,vt,add_assoc,← mul_add,← e] at m
  change (∑ z ∈ missing Z W H, u (z.1%b)*v (z.2%b)) = wasteValue s U V d E at m
  have xeq : point u b W=mid b d W U := by rw [point_decompose _ hb,ud,ur,mid]
  have yeq : point v b H=mid b d H V := by rw [point_decompose _ hb,vd,vt,mid]
  rw [m,xeq,yeq] at geom
  obtain ⟨l,el⟩ := x.finish
  obtain ⟨k,ek⟩ := y.finish
  have h := Cert.extend (x.filled fw hb hd) (y.filled fh hb hd) geom l k
  rw [← el,← ek] at h
  exact h

#print axioms lift

end PalletLoading.Grids
