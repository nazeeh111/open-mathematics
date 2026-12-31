import Machine
import Intervals

namespace IntervalAvoidance.Layout
variable (t : Layout)

def present (w : Word) (x : t.St) : Prop := ∃ y, t.go y w=x

theorem push {w : Word} {x : t.St} (hx : t.present w x) (v : Word) :
    t.present (w++v) (t.go x v) := by
  obtain ⟨y,eq⟩ := hx
  exact ⟨y,by rw [t.app,eq]⟩

/-- Every cyclic interval of d+1 anchors contains a point in the image.
    The other required outputs are the chain and the guard at position zero. -/
structure Good (w : Word) (d : Nat) : Prop where
  core : ∀ i ≤ t.L, t.present w (t.C i)
  dense : ∀ z : Nat, ∃ i ≤ d, t.present w (t.O ((z+i)%t.m))

theorem init : t.Good [] 0 :=
  ⟨fun _ _ => ⟨_,rfl⟩,fun _ => ⟨0,Nat.le_refl _,_,rfl⟩⟩

theorem retain {w : Word} {d : Nat} (ok : t.Good w d) (lt : d < t.p) (u : Nat) :
    ∀ i ≤ t.L, t.present (w++block u) (t.C i) := by
  intro i hi
  cases i with
  | succ i =>
    have h := t.push (ok.core i (by omega)) (block u)
    rwa [t.chain_block (by omega)] at h
  | zero =>
    by_cases e : t.active (u%t.D)
    · obtain ⟨lo,hi⟩ := e
      obtain ⟨j,hj,found⟩ := ok.dense (t.B-u%t.D)
      have h := t.push found (block u)
      have first : t.B-u%t.D+j<t.m := by omega
      rw [t.outer_block (Nat.mod_lt _ t.size.1),Nat.mod_eq_of_lt first,
        show u%t.D+(t.B-u%t.D+j)=t.B+j by omega] at h
      unfold outer at h
      rw [t.read_gap (by omega) (by omega)] at h
      exact h
    · have h := t.push (ok.core t.L (Nat.le_refl _)) (block u)
      rwa [t.end_chain,t.guard_block,if_neg e] at h

/-- Below this clock length all observed tape labels are consecutive. -/
def fee : Nat := 2*t.m-4*t.p

theorem fee_ge : t.m ≤ t.fee := by
  have := t.mass
  unfold fee
  omega

theorem quiet {u i : Nat} (hu : u < t.fee) (hi : i < t.m) :
    t.read (u+i)=some ((u+i)%t.m) := by
  have := t.hb
  have := t.mass
  unfold fee at hu
  rw [t.read_left (by omega),t.lift_before (by omega)]

theorem inexpensive {w : Word} {d : Nat} (ok : t.Good w d) (lt : d < t.p)
    (u : Nat) (hu : u%t.D < t.fee) : t.Good (w++block u) d := by
  refine ⟨t.retain ok lt u,fun z => ?_⟩
  let x := u%t.D
  let y := z+2*t.m-x
  have xr : x < 2*t.m := by unfold x; unfold fee at hu; omega
  have add : x+y=z+2*t.m := by unfold y; omega
  obtain ⟨j,hj,got⟩ := ok.dense y
  have h := t.push got (block u)
  rw [t.outer_block (Nat.mod_lt _ t.size.1)] at h
  have e : (x+(y+j)%t.m)%t.m=(z+j)%t.m := by
    rw [Nat.add_mod_mod,← Nat.add_assoc,add,show z+2*t.m+j=z+j+2*t.m by omega,
      Nat.add_mul_mod_self_right]
  unfold outer at h
  rw [t.quiet hu (Nat.mod_lt _ t.size.1),e] at h
  exact ⟨j,hj,h⟩

theorem paid {w : Word} {d : Nat} (ok : t.Good w d) (lt : d < t.p)
    (u : Nat) : t.Good (w++block u) (d+1) := by
  refine ⟨t.retain ok lt u,fun z => ?_⟩
  have pd : 0 < t.D := by have := t.size; omega
  rcases t.interval (Nat.mod_lt u pd) z (d+1) (by omega) with h|⟨y,plan⟩
  · obtain ⟨active,⟨j,hj,eq⟩⟩ := h
    have g := t.push (ok.core t.L (Nat.le_refl _)) (block u)
    rw [t.end_chain,t.guard_block,if_pos active,eq] at g
    exact ⟨j,hj,g⟩
  obtain ⟨h,hh,hit⟩ := ok.dense y
  obtain ⟨x,readout,⟨j,hj,eq⟩⟩ := plan h (by omega)
  have g := t.push hit (block u)
  rw [t.outer_block (Nat.mod_lt _ t.size.1)] at g
  unfold outer at g
  rw [readout] at g
  subst x
  exact ⟨j,hj,g⟩

private theorem snoc {P : Word → Prop} (base : P [])
    (extend : ∀ w l, P w → P (w++[l])) (w : Word) : P w := by
  have every (v : Word) : P v.reverse := by
    induction v with
    | nil => exact base
    | cons a v ih => rw [List.reverse_cons]; exact extend v.reverse a ih
  simpa using every w.reverse

/-- The pending run of clocks has not yet been charged to a gate. -/
theorem parse (w : Word) (short : w.length < t.p*t.fee) :
    ∃ (v : Word) (u d : Nat), w=v++clock u ∧ d*t.fee+u ≤ w.length ∧ t.Good v d := by
  revert short
  apply snoc (P:=fun s => s.length < t.p*t.fee →
    ∃ (v : Word) (u d : Nat), s=v++clock u ∧ d*t.fee+u ≤ s.length ∧ t.Good v d)
  · intro _
    exact ⟨[],0,0,rfl,by simp,t.init⟩
  intro s l ih len
  have next : (s++[l]).length=s.length+1 := by simp
  obtain ⟨v,u,d,eq,budget,ok⟩ := ih (by omega)
  have lt : d<t.p := by
    apply Nat.lt_of_not_ge
    intro e
    have := Nat.mul_le_mul_right t.fee e
    omega
  by_cases h : l=b
  · subst l
    refine ⟨v,u+1,d,?_,by omega,ok⟩
    rw [eq,show clock (u+1)=clock u++[b] from List.replicate_succ',List.append_assoc]
  have hl : l=a := by
    have e : l=a ∨ l=b := by
      have every : ∀ x : Fin 2, x=a ∨ x=b := by decide
      exact every l
    exact e.resolve_right h
  have e : s++[l]=(v++block u)++clock 0 := by
    rw [eq,hl,List.append_assoc]
    simp only [block,clock,List.replicate_zero,List.append_nil]
  by_cases cheap : u%t.D<t.fee
  · exact ⟨v++block u,0,d,e,by omega,t.inexpensive ok lt u cheap⟩
  have low := Nat.mod_le u t.D
  refine ⟨v++block u,0,d+1,e,?_,t.paid ok lt u⟩
  rw [Nat.succ_mul]
  omega

/-- Every word in the original binary types is covered, including
    an initial or trailing clock run and arbitrary complete turns. -/
theorem lower_sharp (i : Nat) (hi : i < t.L) (w : Word)
    (avoid : StateAvoidance.Avoids t.step (t.C i) w) : t.p*t.fee ≤ w.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨v,u,d,rfl,_,ok⟩ := t.parse w short
  obtain ⟨x,eq⟩ := t.push (ok.core i (by omega)) (clock u)
  rw [t.chain_clock hi] at eq
  exact avoid x eq

theorem lower (i : Nat) (hi : i < t.L) (w : Word)
    (avoid : StateAvoidance.Avoids t.step (t.C i) w) : t.p*t.m ≤ w.length :=
  Nat.le_trans (Nat.mul_le_mul_left _ t.fee_ge) (t.lower_sharp i hi w avoid)

end IntervalAvoidance.Layout
