import Torus
import ManySizes

/-! The diagonal paths. Coordinates are local to a copy, with horizontal
    shift i either 0 or 2m. On a turn, y is even on the first path, odd
    on the reflected path. A signed pair of copies, with two extra cells
    per copy, gives a complete residue system. -/
namespace Diagonal

def Rule (i r y : Int) : Prop :=
  r = 0 ∨ ((r=1 ∨ r= -1) ∧
    ((i=0 ∧ y%2=0) ∨ (i≠0 ∧ y%2=1)))

def Piece (m i x y : Int) : Prop :=
  0 < x+y ∧ x+y < 8*m ∧ Rule i (x-y) y

def Padding (m x y : Int) : Prop :=
  (x=0 ∧ y=0) ∨ (x=4*m ∧ y=4*m)

def Band (m i x y : Int) : Prop :=
  -8*m < x+y ∧ x+y ≤ 8*m ∧ Rule i (x-y) y

def Represents (m d e u v i x y : Int) : Prop :=
  (i=0 ∨ i=2*m) ∧ Band m i x y ∧
    4*d ∣ u-(x+i) ∧ 8*e ∣ v-y

theorem partition {m i x y : Int} (hm : m>1) :
    Band m i x y ↔ Piece m i x y ∨ Piece m i (-x) (-y) ∨ Padding m x y := by
  unfold Band Piece Padding Rule
  omega

theorem choose {m : Int} (odd : m%2=1) (u v : Int) :
    ∃ i r, (i=0 ∨ i=2*m) ∧ Rule i r v ∧ (u-v-i-r)%4=0 := by
  by_cases a : (u-v)%4=0
  · exact ⟨0,0,Or.inl rfl,Or.inl rfl,by omega⟩
  by_cases b : (u-v)%4=2
  · exact ⟨2*m,0,Or.inr rfl,Or.inl rfl,by omega⟩
  by_cases ev : v%2=0
  · by_cases c : (u-v)%4=1
    · exact ⟨0,1,Or.inl rfl,Or.inr ⟨Or.inl rfl,Or.inl ⟨rfl,ev⟩⟩,by omega⟩
    · exact ⟨0,-1,Or.inl rfl,Or.inr ⟨Or.inr rfl,Or.inl ⟨rfl,ev⟩⟩,by omega⟩
  have p : (2*m≠0 ∧ v%2=1) := by omega
  by_cases c : (u-v)%4=1
  · exact ⟨2*m,-1,Or.inr rfl,Or.inr ⟨Or.inr rfl,Or.inr p⟩,by omega⟩
  · exact ⟨2*m,1,Or.inr rfl,Or.inr ⟨Or.inl rfl,Or.inr p⟩,by omega⟩

theorem uniqueRule {m i j r s v w : Int} (odd : m%2=1)
    (pi : i=0 ∨ i=2*m) (pj : j=0 ∨ j=2*m)
    (a : Rule i r v) (b : Rule j s w)
    (x : (i+r-j-s)%4=0) (y : (v-w)%2=0) : i=j ∧ r=s := by
  unfold Rule at a b
  rcases pi with rfl|rfl <;> rcases pj with rfl|rfl <;> omega

theorem bezout {d e : Nat} (odd : (d*e)%2=1) (cop : d.gcd e=1) :
    ∃ a b : Int, (d:Int)*a - 2*(e:Int)*b = 1 := by
  have hd := Strips.odd_index (m:=d*e) rfl odd
  have g : d.gcd (2*e)=1 := by
    have two : d.gcd 2=1 := by rw [Nat.gcd_comm,Nat.gcd_rec,hd]; decide
    exact (Nat.gcd_mul_right_right_of_gcd_eq_one two).trans cop
  obtain ⟨a,b,h⟩ := Strips.coefficients d (2*e)
  rw [g,Int.natCast_mul] at h
  change (d:Int)*a + 2*(e:Int)*b = 1 at h
  refine ⟨a,-b,?_⟩
  rw [Int.mul_neg]
  omega

def Bez (d e : Int) := ∃ a b : Int, d*a-2*e*b=1

theorem period {d e t : Int} (bez : Bez d e)
    (hx : 4*d ∣ t) (hy : 8*e ∣ t) : 8*(d*e) ∣ t := by
  obtain ⟨a,b,h⟩ := bez
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  refine ⟨l*a-k*b,?_⟩
  calc
    t = t*(d*a-2*e*b) := by rw [h,Int.mul_one]
    _ = t*(d*a) - t*(2*e*b) := Int.mul_sub _ _ _
    _ = 8*e*l*(d*a) - 4*d*k*(2*e*b) := by rw [← hk,← hl]
    _ = 8*(d*e)*(l*a-k*b) := by
      rw [Int.mul_sub]
      have z : (8:Int)=4*2 := by decide
      rw [z]
      ac_rfl

theorem unique {m d e u v i j x y z w : Int}
    (odd : m%2=1) (me : m=d*e) (bez : Bez d e)
    (a : Represents m d e u v i x y) (b : Represents m d e u v j z w) :
    i=j ∧ x=z ∧ y=w := by
  obtain ⟨hi,⟨xl,xu,r⟩,hx,hy⟩ := a
  obtain ⟨hj,⟨zl,zu,s⟩,hz,hw⟩ := b
  have dx : 4*d ∣ x+i-(z+j) := by
    rw [show x+i-(z+j)=u-(z+j)-(u-(x+i)) by omega]
    exact Int.dvd_sub hz hx
  have dy : 8*e ∣ y-w := by
    rw [show y-w=v-w-(v-y) by omega]
    exact Int.dvd_sub hw hy
  have p := Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_mul_right 4 d) dx)
  have q := Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_mul_right 8 e) dy)
  obtain ⟨same,line⟩ := uniqueRule odd hi hj r s (by omega) (by omega)
  have t : 8*m ∣ y-w := by
    rw [me]
    apply period bez _ dy
    rw [show y-w=x+i-(z+j) by omega]
    exact dx
  have : y-w=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs t (by omega)
  omega

theorem existence {m d e : Int} (hm : m>1) (odd : m%2=1) (me : m=d*e)
    (bez : Bez d e) (u v : Int) : ∃ i x y, Represents m d e u v i x y := by
  obtain ⟨i,r,hi,rh,h⟩ := choose odd u v
  obtain ⟨a,b,ab⟩ := bez
  let t := (u-v-i-r)/4
  let p := d*(a*t)
  let q := e*(b*t)
  have pt : p-2*q=t := by
    unfold p q
    rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.sub_mul, ab, Int.one_mul]
  let x := u-i-4*p
  let y := v-8*q
  have line : x-y=r := by unfold x y; unfold t at pt; omega
  let k := (x+y+8*m-1)/(16*m)
  have lim : -8*m < x+y-16*(m*k) ∧ x+y-16*(m*k) ≤ 8*m := by
    have low := Int.emod_nonneg (x+y+8*m-1) (by omega : 16*m≠0)
    have high := Int.emod_lt_of_pos (x+y+8*m-1) (by omega : (0:Int)<16*m)
    have hh : 16*m*k + (x+y+8*m-1)%(16*m) = x+y+8*m-1 := Int.ediv_add_emod _ _
    rw [Int.mul_assoc] at hh
    omega
  refine ⟨i,x-8*(m*k),y-8*(m*k),hi,⟨by omega,by omega,?_⟩,?_,?_⟩
  · unfold Rule at *
    unfold y at *
    omega
  · refine ⟨a*t+2*(e*k),?_⟩
    rw [Int.mul_assoc,Int.mul_add d,Int.mul_left_comm d 2,← Int.mul_assoc d e k,← me]
    unfold x p
    omega
  · refine ⟨b*t+d*k,?_⟩
    rw [Int.mul_assoc,Int.mul_add e,← Int.mul_assoc e d k,Int.mul_comm e d,← me]
    unfold y q
    omega

end Diagonal
