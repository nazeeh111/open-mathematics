import Structure

namespace IntervalAvoidance.Layout
variable (t : Layout)

/-- y is the first output label skipped by the block with 2m clocks. -/
def y := t.m-3*t.p

def tail (t : Layout) : Nat → Word
  | 0 => block (3*t.m-t.p)
  | j+1 => block (2*t.m) ++ t.tail j

def witness := a::t.tail t.p

theorem C_ne {i : Nat} (hi : i ≤ t.L) (p : 0 < i) : t.C i ≠ t.C 0 := by
  intro h
  have sz := t.size
  have hn := t.hn
  have e := congrArg Fin.val h
  unfold C at e
  rw [t.lab_lt (by omega),t.lab_lt (by omega)] at e
  omega

theorem O_ne (i : Nat) (hi : i < t.m) : t.O i ≠ t.C 0 := by
  intro h
  have sz := t.size
  have hn := t.hn
  have e := congrArg Fin.val h
  unfold C O at e
  rw [t.lab_lt (by omega),t.lab_lt (by omega)] at e
  omega

theorem last_read {i : Nat} (hi : i < t.m) :
    t.go (t.O i) (block (3*t.m-t.p))=t.C 0 ↔ t.y ≤ i ∧ i < t.y+t.p := by
  let u := 3*t.m-t.p
  have sz := t.size
  have m := t.mass
  have b := t.hb
  have ud : u < t.D := by unfold u; omega
  have ud' : u+i < t.D := by unfold u; omega
  change t.go (t.O i) (block u) = _ ↔ _
  rw [t.outer_block hi,Nat.mod_eq_of_lt ud]
  unfold outer read y
  rw [Nat.mod_eq_of_lt ud']
  dsimp only
  by_cases a : u+i < t.B
  · rw [if_pos a]
    exact iff_of_false (t.O_ne _ (Nat.mod_lt _ sz.1)) (by unfold u at *; omega)
  rw [if_neg a]
  by_cases c : u+i < t.B+t.p
  · rw [if_pos c]
    exact iff_of_true rfl (by unfold u at *; omega)
  rw [if_neg c]
  exact iff_of_false (t.O_ne _ (Nat.mod_lt _ sz.1)) (by unfold u at *; omega)

theorem first_jump {i : Nat} (hi : i < t.m) (j : Nat) :
    let z := t.lift (2*t.m+i)%t.m
    (t.y ≤ z ∧ z+j < t.y+t.p) ↔ (t.y ≤ i ∧ i+(j+1) < t.y+t.p) := by
  let d := 2*t.m+i-(t.B-t.m)
  let r := min (d/t.p) (8*t.p)
  have sz := t.size
  have m := t.mass
  have b := t.hb
  have hp := t.hp
  have dp : d < 4*t.p := by unfold d; omega
  have dr : d/t.p < 4 := by
    apply Nat.lt_of_not_ge
    intro bad
    have := (Nat.le_div_iff_mul_le t.pos).mp bad
    omega
  have sm : r = d/t.p := Nat.min_eq_left (by omega)
  have rem : t.lift (2*t.m+i)%t.m=(i+r)%t.m := by
    change (2*t.m+i+r)%t.m=_
    rw [show 2*t.m+i+r=i+r+2*t.m by omega,Nat.add_mul_mod_self_right]
  dsimp only
  rw [rem]
  unfold y
  by_cases over : t.m ≤ i+r
  · rw [Nat.mod_eq_sub_mod over,Nat.mod_eq_of_lt (by omega : i+r-t.m<t.m)]
    omega
  rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge over)]
  by_cases small : i < t.m-3*t.p
  · have z : d/t.p=0 := Nat.div_eq_of_lt (by unfold d; omega)
    omega
  by_cases large : t.m-3*t.p+t.p ≤ i
  · exact iff_of_false (fun h => Nat.not_lt_of_ge (Nat.le_trans large
      (Nat.le_trans (Nat.le_add_right i r) (Nat.le_add_right _ j))) h.2)
      (fun h => Nat.not_lt_of_ge (Nat.le_trans large (Nat.le_add_right i _)) h.2)
  have yes := (Nat.le_div_iff_mul_le t.pos).mpr
    (show 1*t.p ≤ d by rw [Nat.one_mul]; unfold d; omega)
  have no : d/t.p < 2 := by
    apply Nat.lt_of_not_ge
    intro bad
    have := (Nat.le_div_iff_mul_le t.pos).mp bad
    unfold d at *
    omega
  omega

/-- The complete predecessor set of the suffix on the gate image.
    Each extra 2m-clock block shortens the interval by exactly one
    until the interval is empty. -/
theorem suffix_description (j : Nat) :
    (∀ i ≤ t.L, t.go (t.C i) (t.tail j) ≠ t.C 0) ∧
    (∀ i < t.m, t.go (t.O i) (t.tail j) = t.C 0 ↔
      t.y ≤ i ∧ i+j < t.y+t.p) := by
  have sz := t.size
  have m := t.mass
  have p := t.hp
  have b := t.hb
  induction j with
  | zero =>
    constructor
    · intro i hi
      rw [tail]
      by_cases e : i=t.L
      · have act : t.active (3*t.m-t.p) := by unfold active; omega
        rw [e,t.end_chain,t.guard_block,Nat.mod_eq_of_lt (by omega : 3*t.m-t.p<t.D),if_pos act]
        exact t.O_ne _ sz.1
      rw [t.chain_block (by omega)]
      exact t.C_ne (by omega) (by omega)
    exact fun _ h => t.last_read h
  | succ j ih =>
    constructor
    · intro i hi
      rw [tail,t.app]
      have off : ¬ t.active (2*t.m) := by unfold active; omega
      obtain ⟨x,hx,eq⟩ := t.inactive (by omega) off _ (show t.core (t.C i) from ⟨i,hi,rfl⟩)
      rw [eq]
      exact ih.1 _ hx
    intro i hi
    rw [tail,t.app,t.outer_block hi,Nat.mod_eq_of_lt (by omega : 2*t.m<t.D)]
    have a : t.outer (2*t.m+i)=t.O (t.lift (2*t.m+i)%t.m) := by
      unfold outer
      rw [t.read_left (by omega)]
    rw [a,ih.2 _ (Nat.mod_lt _ sz.1)]
    exact t.first_jump hi j

theorem upper : StateAvoidance.Avoids t.step (t.C 0) t.witness := by
  intro x
  change t.go (t.step x a) (t.tail t.p) ≠ t.C 0
  obtain ⟨left,right⟩ := t.suffix_description t.p
  rcases t.gate_image x with ⟨i,hi,e⟩|⟨i,hi,e⟩
  · rw [e]; exact left _ hi
  rw [e]
  intro h
  have := (right _ hi).mp h
  omega

theorem length : t.witness.length=2*(t.p*t.m)+3*t.m+2 := by
  have l (j : Nat) :
      (t.tail j).length = 2*(j*t.m)+j+(3*t.m-t.p+1) := by
    induction j with
    | zero => simp [tail,block,clock]
    | succ j ih =>
      rw [tail,List.length_append,ih,Nat.succ_mul j t.m]
      have h : (block (2*t.m)).length=2*t.m+1 := by simp [block,clock]
      rw [h]
      omega
  have := t.mass
  rw [witness,List.length_cons,l]
  omega

end IntervalAvoidance.Layout
