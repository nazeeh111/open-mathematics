import Std

/-! Exact covering of the cell torus for two translated copies.
All variables in lengths, coordinates and congruences are integers.
The end result quantifies over every residue, without an enumeration bound. -/
namespace Strips

def Piece (m x y : Int) : Prop :=
  (x = 0 ∧ y = 1) ∨
  (0 < x ∧ x < 3*m ∧
    ((-2 ≤ 2*x-3*y ∧ 2*x-3*y ≤ 2) ∨
     ((2*x-3*y = -3 ∨ 2*x-3*y = 3) ∧ x % 6 = 0)))

def Band (m x y : Int) : Prop :=
  -3*m < x ∧ x ≤ 3*m ∧
    ((-2 ≤ 2*x-3*y ∧ 2*x-3*y ≤ 2) ∨
     ((2*x-3*y = -3 ∨ 2*x-3*y = 3) ∧ x % 2 = 0))

def Padding (m x y : Int) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 3*m ∧ y = 2*m)

theorem partition {m x y : Int} (hm : m > 1) (ho : m%2 = 1) :
    Band m x y ↔ Piece m x y ∨ Piece m (-x) (-y) ∨ Padding m x y := by
  unfold Piece Band Padding
  omega

theorem disjoint {m x y : Int} (hm : m > 1) :
    (Piece m x y → ¬ Piece m (-x) (-y) ∧ ¬ Padding m x y) ∧
    (Piece m (-x) (-y) → ¬ Padding m x y) := by
  unfold Piece Padding
  omega

/-- The copy is indexed by its horizontal shift, either 0 or 3m. -/
def Represents (m d e u v shift x y : Int) : Prop :=
  (shift = 0 ∨ shift = 3*m) ∧ Band m x y ∧
    6*d ∣ u - (x + shift) ∧ 4*e ∣ v - y

private theorem combine {d e t : Int} (g : d.natAbs.gcd e.natAbs = 1)
    (hd : d ∣ t) (he : e ∣ t) : d*e ∣ t := by
  have h := Nat.gcd_mul_lcm d.natAbs e.natAbs
  rw [g, Nat.one_mul] at h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, ← h]
  exact Nat.lcm_dvd (Int.natAbs_dvd_natAbs.mpr hd) (Int.natAbs_dvd_natAbs.mpr he)

private theorem shiftPair {m i j : Int}
    (ho : m%2 = 1) (hi : i = 0 ∨ i = 3*m) (hj : j = 0 ∨ j = 3*m) :
    (∃ w, i-j = 3*w) ∧ (i=j ∨ (i-j)%2 = 1) := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact ⟨⟨0,by omega⟩,Or.inl rfl⟩
  · exact ⟨⟨-m,by omega⟩,Or.inr (by omega)⟩
  · exact ⟨⟨m,by omega⟩,Or.inr (by omega)⟩
  · exact ⟨⟨0,by omega⟩,Or.inl rfl⟩

private theorem bounds {m x y : Int} (h : Band m x y) :
    -3 ≤ 2*x-3*y ∧ 2*x-3*y ≤ 3 ∧
    ((2*x-3*y = -3 ∨ 2*x-3*y = 3) → x%2=0) := by
  unfold Band at h
  omega

private theorem extremes {r s k : Int} (hr : -3 ≤ r) (hr' : r ≤ 3)
    (hs : -3 ≤ s) (hs' : s ≤ 3) (he : r-s=6*k) :
    r=s ∨ ((r= -3 ∨ r=3) ∧ (s= -3 ∨ s=3)) := by
  have : k= -1 ∨ k=0 ∨ k=1 := by omega
  rcases this with rfl|rfl|rfl <;> omega

private theorem collision {m x y x' y' i j : Int}
    (ho : m%2 = 1) (ha : Band m x y) (hb : Band m x' y')
    (hi : i = 0 ∨ i = 3*m) (hj : j = 0 ∨ j = 3*m)
    (hp : (x+i-x'-j)%6 = 0) (hq : (y-y')%4 = 0) :
    i = j ∧ 2*(x-x') = 3*(y-y') := by
  obtain ⟨al,au,ap⟩ := bounds ha
  obtain ⟨bl,bu,bp⟩ := bounds hb
  obtain ⟨⟨w,hw⟩,hij⟩ := shiftPair ho hi hj
  clear ha hb hi hj ho
  let k := (x+i-x'-j)/6 - (y-y')/4
  have hh : (2*x-3*y)-(2*x'-3*y') + 2*(i-j) = 12*k := by unfold k; omega
  have hh' : (2*x-3*y)-(2*x'-3*y') = 6*(2*k-w) := by omega
  have eq : i=j := by
    rcases hij with h|h
    · exact h
    · rcases extremes al au bl bu hh' with et|⟨a,b⟩
      · have : i-j=6*k := by omega
        omega
      · have := ap a
        have := bp b
        omega
  have : k=0 := by omega
  exact ⟨eq,by omega⟩

theorem unique {m d e u v i j x y x' y' : Int} (ho : m%2 = 1)
    (hm : m = d*e) (g : d.natAbs.gcd e.natAbs = 1)
    (p : Represents m d e u v i x y) (q : Represents m d e u v j x' y') :
    i = j ∧ x = x' ∧ y = y' := by
  obtain ⟨hi,ha,hx,hy⟩ := p
  obtain ⟨hj,hb,hx',hy'⟩ := q
  have hp : 6*d ∣ x+i-x'-j := by
    rw [show x+i-x'-j = u-(x'+j)-(u-(x+i)) by omega]
    exact Int.dvd_sub hx' hx
  have hq : 4*e ∣ y-y' := by
    rw [show y-y' = v-y'-(v-y) by omega]
    exact Int.dvd_sub hy' hy
  have hh := collision ho ha hb hi hj
    (Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_mul_right 6 d) hp))
    (Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_mul_right 4 e) hq))
  obtain ⟨heq, hs⟩ := hh
  have p6 : 6*d ∣ x-x' := by
    rw [show x-x' = x+i-x'-j by omega]
    exact hp
  have hl := Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_mul_right 6 d) p6)
  let t := (x-x')/6
  have ht : x-x'=6*t := by unfold t; omega
  have hu : y-y'=4*t := by omega
  rw [ht] at p6
  rw [hu] at hq
  have mt : m ∣ t := hm.symm ▸ combine g
    ((Int.mul_dvd_mul_iff_left (by decide : (6:Int) ≠ 0)).mp p6)
    ((Int.mul_dvd_mul_iff_left (by decide : (4:Int) ≠ 0)).mp hq)
  unfold Band at ha hb
  have : t = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs mt (by omega)
  omega

private theorem chooseShift {m : Int} (ho : m%2 = 1) (u v : Int) :
    ∃ i r : Int, (i=0 ∨ i=3*m) ∧ (r-(2*(u-i)-3*v))%12=0 ∧
    ((-2 ≤ r ∧ r ≤ 2) ∨ ((r = -3 ∨ r = 3) ∧ (u-i)%2=0)) := by
  let t := 2*u-3*v
  let r := (t+5)%12 - 5
  have rt : r=t-12*((t+5)/12) := by unfold r; omega
  have rb : -5 ≤ r ∧ r ≤ 6 := by unfold r; omega
  have h0 : (r-(2*(u-0)-3*v))%12=0 := by
    rw [show r-(2*(u-0)-3*v) = -12*((t+5)/12) by unfold t at *; omega]
    omega
  have h1 : (r-6-(2*(u-3*m)-3*v))%12=0 := by
    rw [show r-6-(2*(u-3*m)-3*v) = 12*(m/2-(t+5)/12) by unfold t at *; omega]
    omega
  have h2 : (r+6-(2*(u-3*m)-3*v))%12=0 := by
    rw [show r+6-(2*(u-3*m)-3*v) = 12*(m/2-(t+5)/12+1) by unfold t at *; omega]
    omega
  by_cases p : (-2 ≤ r ∧ r ≤ 2) ∨ ((r=3 ∨ r= -3) ∧ u%2=0)
  · exact ⟨0,r,Or.inl rfl,h0,by omega⟩
  · by_cases k : r>0
    · exact ⟨3*m,r-6,Or.inr rfl,h1,by omega⟩
    · exact ⟨3*m,r+6,Or.inr rfl,h2,by omega⟩

theorem existence {m d e : Int} (hm : m > 1) (ho : m%2 = 1) (me : m=d*e)
    (bez : ∃ a b : Int, d*a - e*b = 1) (u v : Int) :
    ∃ i x y : Int, Represents m d e u v i x y := by
  obtain ⟨a,b,h⟩ := bez
  obtain ⟨i,r,hi,hs,hr⟩ := chooseShift ho u v
  let t := (r-(2*(u-i)-3*v))/12
  have htt : 12*t = r-(2*(u-i)-3*v) := by unfold t; omega
  let p := d*(a*t)
  let q := e*(b*t)
  have pq : p-q = t := by
    unfold p q
    rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.sub_mul, h, Int.one_mul]
  let x := u-i+6*p
  let y := v+4*q
  let k := (x+3*m-1)/(6*m)
  have lim : -3*m < x-6*(m*k) ∧ x-6*(m*k) ≤ 3*m := by
    have hpos : 0 < 6*m := by omega
    have hu := Int.emod_lt_of_pos (x+3*m-1) hpos
    have hl := Int.emod_nonneg (x+3*m-1) (by omega : 6*m ≠ 0)
    have hh : 6*m*k + (x+3*m-1)%(6*m) = x+3*m-1 := Int.ediv_add_emod _ _
    rw [Int.mul_assoc] at hh
    omega
  refine ⟨i, x-6*(m*k), y-4*(m*k), hi, ⟨lim.1, lim.2, ?_⟩, ?_, ?_⟩
  · unfold x y
    omega
  · refine ⟨e*k-a*t, ?_⟩
    rw [Int.mul_assoc, Int.mul_sub, ← Int.mul_assoc d e k, ← me]
    unfold x p
    omega
  · refine ⟨d*k-b*t, ?_⟩
    rw [Int.mul_assoc, Int.mul_sub, ← Int.mul_assoc e d k, Int.mul_comm e d, ← me]
    unfold y q
    omega

end Strips

