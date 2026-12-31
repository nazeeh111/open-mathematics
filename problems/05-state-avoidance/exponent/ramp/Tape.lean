import Std

namespace IntervalAvoidance

/-- p is the length of the interval sent to the chain, m is the number
    of anchors, B is the start of that interval, D the ring length,
    L the length of the chain and n the total number of states. -/
structure Layout where
  p : Nat
  m : Nat
  B : Nat
  D : Nat
  L : Nat
  n : Nat
  hp : 2 ≤ p
  hm : m = 4*p*p
  hb : B+4*p = 4*m
  hd : D = 2*B+p
  hl : 1 ≤ L
  hn : n = L+2*D

namespace Layout
variable (t : Layout)

theorem mass : 8*t.p ≤ t.m := by
  have h := Nat.mul_le_mul_left (4*t.p) t.hp
  have := t.hm
  omega

theorem size : 0 < t.m ∧ 3*t.m ≤ t.B ∧ t.B+t.p+t.m < t.D ∧ 0 < t.n := by
  have := t.mass
  have := t.hp
  have := t.hb
  have := t.hd
  have := t.hn
  omega

theorem pos : 0 < t.p := by have := t.hp; omega

/-- Number of output labels skipped before a compressed tape position. -/
def jumps (x : Nat) := min ((x-(t.B-t.m))/t.p) (8*t.p)

def lift (x : Nat) := x + t.jumps x

def active (u : Nat) : Prop := u ≤ t.B ∧ t.B+t.p ≤ u+t.m

instance (u : Nat) : Decidable (t.active u) := by unfold active; infer_instance

/-- The unwrapped physical position x may extend into the next turn. -/
def read (x : Nat) : Option Nat :=
  let i := x % t.D
  if i < t.B then some (t.lift i % t.m)
  else if i < t.B+t.p then none
  else some (t.lift (i-t.p) % t.m)

private theorem divmono {x y : Nat} (h : x ≤ y) : x/t.p ≤ y/t.p :=
  (Nat.le_div_iff_mul_le t.pos).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) h)

theorem lift_mono {x y : Nat} (h : x ≤ y) : t.lift x + (y-x) ≤ t.lift y := by
  have := t.divmono (Nat.sub_le_sub_right h (t.B-t.m))
  unfold lift jumps
  omega

theorem lift_local {x y : Nat} (h : x ≤ y) (len : y ≤ x+t.p) :
    t.lift y ≤ t.lift x + (y-x) + 1 := by
  have h' : y-(t.B-t.m) ≤ x-(t.B-t.m)+t.p := by omega
  have upper := t.divmono h'
  rw [Nat.add_div_right _ t.pos] at upper
  unfold lift jumps
  omega

theorem lift_before {x : Nat} (h : x ≤ t.B-t.m) : t.lift x = x := by
  simp [lift,jumps,Nat.sub_eq_zero_of_le h]

theorem lift_B : t.lift t.B = 4*t.m := by
  have sz := t.size
  have d : t.m/t.p = 4*t.p := by rw [t.hm,Nat.mul_div_cancel _ t.pos]
  unfold lift jumps
  rw [show t.B-(t.B-t.m)=t.m by omega,d]
  have := t.hb
  omega

theorem lift_after {x : Nat} (h : t.B+t.m ≤ x) : t.lift x = x+8*t.p := by
  have sz := t.size
  have h1 : 8*t.p*t.p = 2*t.m := by
    rw [t.hm,show 8*t.p=2*(4*t.p) by omega,Nat.mul_assoc]
  have h2 : 8*t.p ≤ (x-(t.B-t.m))/t.p :=
    (Nat.le_div_iff_mul_le t.pos).mpr (by omega)
  exact congrArg (x+·) (Nat.min_eq_right h2)

/-- An interval of m-p entries near the physical gap covers a full turn
    and leaves room to take a further p-1 successive inputs. -/
theorem long_enough {l : Nat} (lo : t.B-t.m ≤ l) (hi : l ≤ t.B) :
    t.lift l + t.m-1 ≤ t.lift (l+(t.m-2*t.p-1)) := by
  have sz := t.size
  have m := t.mass
  have p := t.hp
  have eq : 2*t.p*t.p+2*t.p*t.p=t.m := by
    rw [← Nat.add_mul,show 2*t.p+2*t.p=4*t.p by omega,t.hm]
  have advance : l-(t.B-t.m) + 2*t.p*t.p ≤ l+(t.m-2*t.p-1)-(t.B-t.m) := by
    omega
  have bonus := t.divmono advance
  rw [Nat.add_mul_div_right _ _ t.pos] at bonus
  have upper : (l-(t.B-t.m))/t.p ≤ t.m/t.p := t.divmono (by omega)
  have divm : t.m/t.p=4*t.p := by rw [t.hm,Nat.mul_div_cancel _ t.pos]
  rw [divm] at upper
  have extra : t.jumps l + 2*t.p ≤ t.jumps (l+(t.m-2*t.p-1)) := by
    unfold jumps
    rw [Nat.min_eq_left (by omega : (l-(t.B-t.m))/t.p ≤ 8*t.p)]
    exact Nat.le_min.mpr ⟨bonus,by omega⟩
  unfold lift
  omega

theorem read_left {i : Nat} (hi : i < t.B) :
    t.read i = some (t.lift i % t.m) := by
  have sz := t.size
  simp [read,Nat.mod_eq_of_lt (by omega : i < t.D),hi]

theorem read_gap {i : Nat} (lo : t.B ≤ i) (hi : i < t.B+t.p) :
    t.read i = none := by
  have sz := t.size
  simp [read,Nat.mod_eq_of_lt (by omega : i < t.D),Nat.not_lt.mpr lo,hi]

theorem read_right {i : Nat} (lo : t.B+t.p ≤ i) (hi : i < t.D+t.m) :
    t.read i = some (t.lift (i-t.p) % t.m) := by
  have sz := t.size
  by_cases h : i < t.D
  · simp [read,Nat.mod_eq_of_lt h,show ¬ i < t.B by omega,Nat.not_lt.mpr lo]
  have hd := t.hd
  have hb := t.hb
  have e : t.read i = t.read (i-t.D) := by
    unfold read
    rw [Nat.mod_eq_sub_mod (by omega : i ≥ t.D)]
  rw [e,t.read_left (by omega),t.lift_before (by omega),t.lift_after (by omega)]
  rw [show i-t.p+8*t.p = i-t.D+8*t.m by omega,Nat.add_mul_mod_self_right]

theorem early {u i : Nat} (hu : u < t.m) (hi : i < t.m) :
    t.read (u+i) = some ((u+i)%t.m) := by
  have sz := t.size
  rw [t.read_left (by omega),t.lift_before (by omega)]

end Layout
end IntervalAvoidance
