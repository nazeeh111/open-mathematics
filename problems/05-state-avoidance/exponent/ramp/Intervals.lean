import Tape

namespace IntervalAvoidance

/-- Start a lift of the interval at the first representative no smaller than a. -/
theorem align {m : Nat} (pos : 0 < m) (a z : Nat) :
    ∃ c, a ≤ c ∧ c < a+m ∧ c%m = z%m := by
  let b := z+m-a%m
  have ra := Nat.mod_lt a pos
  refine ⟨a+b%m,by omega,by have := Nat.mod_lt b pos; omega,?_⟩
  rw [Nat.add_mod_mod,← Nat.mod_add_mod,show a%m+b=z+m by unfold b; omega,
    Nat.add_mod_right]

theorem mod_shift {a b m : Nat} (eq : a%m=b%m) (i : Nat) :
    (a+i)%m=(b+i)%m := by
  rw [← Nat.mod_add_mod,eq,Nat.mod_add_mod]

namespace Layout
variable (t : Layout)

def Arc (z d x : Nat) := ∃ j ≤ d, x = (z+j)%t.m

def covered (u z d : Nat) :=
  (t.active u ∧ t.Arc z d 0) ∨
  ∃ y, ∀ h < d, ∃ x, t.read (u+(y+h)%t.m) = some x ∧ t.Arc z d x

theorem arc_lift {z d c x : Nat} (matchc : c%t.m=z%t.m) (lo : c ≤ x) (hi : x ≤ c+d) :
    t.Arc z d (x%t.m) := by
  refine ⟨x-c,by omega,?_⟩
  have := mod_shift matchc (x-c)
  rwa [Nat.add_sub_of_le lo] at this

private theorem first (l c r : Nat) (hit : c ≤ t.lift (l+r)) :
    ∃ j ≤ r, c ≤ t.lift (l+j) ∧ (j = 0 ∨ t.lift (l+(j-1)) < c) := by
  induction r with
  | zero => exact ⟨0,Nat.le_refl _,hit,Or.inl rfl⟩
  | succ r ih =>
    by_cases h : c ≤ t.lift (l+r)
    · obtain ⟨j,hj,h⟩ := ih h
      exact ⟨j,by omega,h⟩
    exact ⟨r+1,Nat.le_refl _,hit,Or.inr (by simpa using Nat.lt_of_not_ge h)⟩

/-- Starting at the first crossing of c, d successive positions give
    labels in the target interval of d+1 integers. -/
theorem traverse {l c d j : Nat} (lo : t.lift l ≤ c)
    (atj : c ≤ t.lift (l+j)) (bef : j = 0 ∨ t.lift (l+(j-1)) < c)
    (dp : d ≤ t.p) :
    t.lift l + j ≤ c ∧ ∀ h < d,
      c ≤ t.lift (l+j+h) ∧ t.lift (l+j+h) ≤ c+d := by
  constructor
  · rcases bef with rfl|less
    · omega
    have := t.lift_mono (by omega : l ≤ l+(j-1))
    omega
  intro h hh
  have := t.lift_mono (by omega : l+j ≤ l+j+h)
  refine ⟨by omega,?_⟩
  rcases bef with rfl|less
  · have := t.lift_local (by omega : l ≤ l+0+h) (by omega)
    omega
  have := t.lift_local (by omega : l+(j-1) ≤ l+j+h) (by omega)
  omega

theorem whole {u l : Nat} (gate : ∀ i < t.m,
    t.read (u+i)=some (t.lift (l+i)%t.m)) (z d : Nat) (dp : d ≤ t.p) :
    t.covered u z d := by
  have sz := t.size
  have m := t.mass
  obtain ⟨c,lo,hi,matchc⟩ := align sz.1 (t.lift l) z
  have reach := t.lift_mono (by omega : l ≤ l+(t.m-1))
  obtain ⟨j,hj,atj,bef⟩ := t.first l c (t.m-1) (by omega)
  obtain ⟨start,arc⟩ := t.traverse lo atj bef dp
  right
  refine ⟨j,fun h hh => ?_⟩
  rw [gate _ (Nat.mod_lt _ sz.1)]
  refine ⟨_,rfl,?_⟩
  by_cases line : j+h < t.m
  · rw [Nat.mod_eq_of_lt line,← Nat.add_assoc]
    exact t.arc_lift matchc (arc h hh).1 (arc h hh).2
  let b := j+h-t.m
  have rb : (j+h)%t.m = b := by
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt line)]
    exact Nat.mod_eq_of_lt (by omega)
  have a := t.lift_mono (by omega : l ≤ l+b)
  have e := t.lift_local (by omega : l ≤ l+b) (by unfold b; omega)
  have bx : b+t.m=j+h := by unfold b; omega
  have h' := t.arc_lift (d:=d) (x:=t.lift (l+b)+t.m) matchc (by omega) (by omega)
  rwa [Nat.add_mod_right,← rb] at h'

theorem near_gap {u : Nat} (a : t.B < u+t.m) (b : u < t.B+t.p)
    (z d : Nat) (dp : d ≤ t.p) : t.covered u z d := by
  let l := min u t.B
  have lo : t.B-t.m ≤ l := by unfold l; omega
  have hi : l ≤ t.B := Nat.min_le_right _ _
  have lu : l ≤ u := Nat.min_le_left _ _
  have sz := t.size
  obtain ⟨c,hc,hc',matchc⟩ := align sz.1 (t.lift l) z
  have reach := t.long_enough lo hi
  obtain ⟨j,hj,atj,bef⟩ := t.first l c (t.m-2*t.p-1) (by omega)
  obtain ⟨_,arc⟩ := t.traverse hc atj bef dp
  have mass := t.mass
  by_cases rightSide : t.B ≤ l+j
  · right
    have offset : u ≤ l+j+t.p := by omega
    refine ⟨l+j+t.p-u,fun h hh => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : l+j+t.p-u+h < t.m),
      show u+(l+j+t.p-u+h)=l+j+h+t.p by omega,t.read_right (by omega) (by omega),
      Nat.add_sub_cancel]
    exact ⟨_,rfl,t.arc_lift matchc (arc h hh).1 (arc h hh).2⟩
  have ul : u=l := by unfold l at *; omega
  by_cases leftSide : l+j+d ≤ t.B
  · right
    refine ⟨j,fun h hh => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : j+h < t.m),ul,← Nat.add_assoc,t.read_left (by omega)]
    exact ⟨_,rfl,t.arc_lift matchc (arc h hh).1 (arc h hh).2⟩
  left
  refine ⟨by unfold active; omega,?_⟩
  obtain ⟨lw,up⟩ := arc (t.B-(l+j)) (by omega)
  rw [Nat.add_sub_of_le (by omega : l+j ≤ t.B)] at lw up
  have z0 := t.arc_lift matchc lw up
  rw [t.lift_B,Nat.mul_mod_left] at z0
  exact z0

theorem interval {u : Nat} (hu : u < t.D) (z d : Nat) (dp : d ≤ t.p) :
    t.covered u z d := by
  by_cases a : u+t.m ≤ t.B
  · refine t.whole (l:=u) ?_ z d dp
    intro i hi
    exact t.read_left (by omega)
  by_cases b : t.B+t.p ≤ u
  · refine t.whole (l:=u-t.p) ?_ z d dp
    intro i hi
    rw [t.read_right (by omega) (by omega),show u+i-t.p=u-t.p+i by omega]
  exact t.near_gap (by omega) (by omega) z d dp

end Layout
end IntervalAvoidance
