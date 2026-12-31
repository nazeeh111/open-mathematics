import Machine

namespace IntervalAvoidance.Layout
open StateAvoidance
variable (t : Layout)

def core (x : t.St) := ∃ i ≤ t.L, x=t.C i
def stays (w : Word) := ∀ x, t.core x → t.core (t.go x w)

theorem one : 0 < t.L := t.hl
theorem period : 0 < t.D := by have := t.size; omega
theorem guard_core : t.core (t.G 0) := ⟨t.L,Nat.le_refl _,t.end_chain.symm⟩
theorem first_core : t.core (t.C 0) := ⟨0,Nat.zero_le _,rfl⟩

theorem inactive {u : Nat} (hu : u < t.D) (off : ¬ t.active u) :
    t.stays (block u) := by
  rintro _ ⟨i,hi,rfl⟩
  by_cases eq : i=t.L
  · rw [eq,t.end_chain,t.guard_block,Nat.mod_eq_of_lt hu,if_neg off]
    exact t.first_core
  rw [t.chain_block (by omega)]
  exact ⟨i+1,by omega,rfl⟩

theorem short_off {u : Nat} (hu : u < t.m) : ¬ t.active u := by
  have := t.size
  unfold active
  omega

theorem gate_image (x : t.St) :
    t.core (t.step x a) ∨ ∃ i < t.m, t.step x a = t.O i := by
  rcases t.cases_st x with ⟨i,h,rfl⟩|⟨i,h,rfl⟩|⟨i,h,rfl⟩
  · rw [t.chain h,if_pos rfl]
    exact Or.inl ⟨i+1,by omega,rfl⟩
  · rw [t.guard h,if_pos rfl]
    split
    · exact Or.inr ⟨0,t.size.1,rfl⟩
    exact Or.inl t.first_core
  · rw [t.outside h,if_pos rfl]
    unfold outer
    by_cases a : i<t.B
    · rw [t.read_left a]
      exact Or.inr ⟨_,Nat.mod_lt _ t.size.1,rfl⟩
    by_cases b : i<t.B+t.p
    · rw [t.read_gap (by omega) b]
      exact Or.inl t.first_core
    have := t.size
    rw [t.read_right (by omega) (by omega)]
    exact Or.inr ⟨_,Nat.mod_lt _ t.size.1,rfl⟩

theorem partial_gate : t.stays (block (t.B+1)) ∧
    t.go (t.O 0) (block (t.B+1))=t.C 0 := by
  have := t.size
  have := t.hp
  have lt : t.B+1 < t.D := by omega
  refine ⟨t.inactive lt (by unfold active; omega),?_⟩
  rw [t.outer_block t.size.1,Nat.mod_eq_of_lt lt,Nat.add_zero]
  unfold outer
  rw [t.read_gap (by omega) (by omega)]

theorem capture (x : t.St) : ∃ w, t.stays w ∧ t.core (t.go x w) := by
  have sz := t.size
  have sv := t.inactive (u:=0) t.period (t.short_off sz.1)
  rcases t.gate_image x with h|⟨i,hi,eq⟩
  · exact ⟨block 0,sv,h⟩
  let j := (t.m-i)%t.m
  have hj : j < t.m := Nat.mod_lt _ sz.1
  have sm : t.stays (block j) := t.inactive (by omega) (t.short_off hj)
  obtain ⟨sp,cp⟩ := t.partial_gate
  refine ⟨block 0 ++ block j ++ block (t.B+1),?_,?_⟩
  · intro y hy
    rw [t.app,t.app]
    exact sp _ (sm _ (sv _ hy))
  · rw [t.app,t.app]
    change t.core (t.go (t.go (t.step x a) (block j)) _)
    have zero : (j+i)%t.m=0 := by
      unfold j
      rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega : i ≤ t.m),Nat.mod_self]
    rw [eq,t.outer_block hi,Nat.mod_eq_of_lt (by omega : j<t.D)]
    have t0 : t.outer (j+i)=t.O 0 := by
      unfold outer
      rw [t.early hj hi,zero]
    rw [t0,cp]
    exact t.first_core

theorem enter : ∃ u, ∀ x, t.core (t.go x u) := by
  have finite (xs : List t.St) : ∃ u, ∀ x ∈ xs, t.core (t.go x u) := by
    induction xs with
    | nil => exact ⟨[],by simp⟩
    | cons x xs ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,sv,hv⟩ := t.capture (t.go x u)
      refine ⟨u++v,fun y hy => ?_⟩
      rw [t.app]
      rcases List.mem_cons.mp hy with rfl|mem
      · exact hv
      exact sv _ (hu y mem)
  obtain ⟨w,h⟩ := finite (List.finRange t.n)
  refine ⟨w,fun x => h x ?_⟩
  apply List.mem_iff_getElem.mpr
  exact ⟨x.val,by simp,by simp⟩

theorem climb {i j : Nat} (h : i+j ≤ t.L) :
    t.go (t.C i) (List.replicate j a) = t.C (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ',t.app,ih (by omega)]
    change t.step (t.C (i+j)) a = _
    rw [t.chain (by omega),if_pos rfl,Nat.add_assoc]

theorem one_turn {i : Nat} (hi : i ≤ t.L) :
    t.go (t.C i) (List.replicate (t.L+1) a)=t.C i := by
  have sum : List.replicate (t.L+1) a =
      List.replicate (t.L-i) a ++ [a] ++ List.replicate i a := by
    have add (j k : Nat) : List.replicate (j+k) a =
        List.replicate j a ++ List.replicate k a := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
    rw [← List.replicate_succ',← add,show t.L-i+1+i=t.L+1 by omega]
  rw [sum,t.app,t.app,t.climb (by omega),Nat.add_sub_of_le hi,t.end_chain]
  have z : t.go (t.G 0) [a] = t.C 0 := by
    change t.step (t.G 0) a = _
    rw [t.guard t.period,if_pos rfl,if_neg (t.short_off t.size.1)]
  rw [z,t.climb (by omega),Nat.zero_add]

/-- This word moves each nonfinal core label one step forward and
    fixes the last. It is therefore a reset on the core when iterated. -/
def pushword := block t.B ++ block (t.B+1) ++ List.replicate t.L a

theorem pushword_action {i : Nat} (hi : i ≤ t.L) :
    t.go (t.C i) t.pushword=t.C (min (i+1) t.L) := by
  unfold pushword
  rw [t.app,t.app]
  by_cases e : i=t.L
  · have sz := t.size
    have := t.mass
    have act : t.active t.B := by unfold active; omega
    rw [e,t.end_chain,t.guard_block,Nat.mod_eq_of_lt (by omega : t.B<t.D),
      if_pos act,t.partial_gate.2,t.climb (by omega),Nat.zero_add,Nat.min_eq_right (by omega)]
  have off : ¬t.active (t.B+1) := by unfold active; omega
  have u : t.go (t.C (i+1)) (block (t.B+1)) = t.go (t.C (i+1)) [a] := by
    by_cases f : i+1=t.L
    · have := t.size
      have := t.hp
      rw [f,t.end_chain,t.guard_block,Nat.mod_eq_of_lt (by omega : t.B+1<t.D),if_neg off]
      change t.C 0 = t.step (t.G 0) a
      rw [t.guard t.period,if_pos rfl,if_neg (t.short_off t.size.1)]
    rw [t.gate,t.chain_clock (by omega)]
    rfl
  rw [t.chain_block (by omega),u,← t.app,show [a] ++ List.replicate t.L a =
    List.replicate (t.L+1) a from List.replicate_succ.symm,t.one_turn (by omega),
    Nat.min_eq_left (by omega)]

theorem synchronizes : Synchronizing t.step := by
  have shift (s : Nat) : ∃ v, ∀ i ≤ t.L, t.go (t.C i) v=t.C (min (i+s) t.L) := by
    induction s with
    | zero => exact ⟨[],fun i h => by rw [Nat.add_zero,Nat.min_eq_left h]; rfl⟩
    | succ s ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨v++t.pushword,fun i h => ?_⟩
      rw [t.app,hv i h,t.pushword_action (Nat.min_le_right _ _),
        show min (min (i+s) t.L+1) t.L=min (i+(s+1)) t.L by omega]
  obtain ⟨v,hv⟩ := shift t.L
  obtain ⟨u,hu⟩ := t.enter
  refine ⟨u++v,t.C t.L,fun x => ?_⟩
  change t.go x _ = _
  obtain ⟨i,hi,eq⟩ := hu x
  rw [t.app,eq,hv i hi,Nat.min_eq_right (by omega)]

theorem connected : StronglyConnected t.step := by
  have all (x : t.St) : ∃ u, t.go (t.C 0) u=x := by
    have chain (i : Nat) (hi : i ≤ t.L) :
        t.go (t.C 0) (List.replicate i a)=t.C i := by
      rw [t.climb (by omega),Nat.zero_add]
    have from_guard : t.go (t.C 0) (List.replicate t.L a)=t.G 0 := chain t.L (Nat.le_refl _)
    rcases t.cases_st x with ⟨i,h,rfl⟩|⟨i,h,rfl⟩|⟨i,h,rfl⟩
    · exact ⟨_,chain i (by omega)⟩
    · refine ⟨List.replicate t.L a ++ clock i,?_⟩
      rw [t.app,from_guard,t.guard_clock t.period,Nat.zero_add,Nat.mod_eq_of_lt h]
    · have sz := t.size
      have := t.mass
      have act : t.active t.B := by unfold active; omega
      refine ⟨List.replicate t.L a ++ block t.B ++ clock i,?_⟩
      rw [t.app,t.app,from_guard,t.guard_block,Nat.mod_eq_of_lt (by omega : t.B<t.D),
        if_pos act,t.outer_clock t.period,Nat.zero_add,Nat.mod_eq_of_lt h]
  intro x y
  obtain ⟨u,_,⟨i,hi,eq⟩⟩ := t.capture x
  obtain ⟨v,hv⟩ := all y
  refine ⟨u ++ List.replicate (t.L-i) a ++ [a] ++ v,?_⟩
  change t.go x _ = _
  rw [t.app,t.app,t.app,eq,t.climb (by omega),Nat.add_sub_of_le hi,t.end_chain]
  have z : t.go (t.G 0) [a]=t.C 0 := by
    change t.step (t.G 0) a = _
    rw [t.guard t.period,if_pos rfl,if_neg (t.short_off t.size.1)]
  rw [z,hv]

end IntervalAvoidance.Layout
