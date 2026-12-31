import Tape
import StateAvoidance

namespace IntervalAvoidance
open StateAvoidance

abbrev Word := List (Fin 2)
def a : Fin 2 := 0
def b : Fin 2 := 1
def clock (u : Nat) : Word := List.replicate u b
def block (u : Nat) : Word := clock u ++ [a]

namespace Layout
variable (t : Layout)

abbrev St := Fin t.n
def lab (x : Nat) : t.St := ⟨x%t.n,Nat.mod_lt _ t.size.2.2.2⟩
def C (x : Nat) := t.lab x
def G (x : Nat) := t.lab (t.L+x)
def O (x : Nat) := t.lab (t.L+t.D+x)

def outer (x : Nat) : t.St :=
  match t.read x with
  | none => t.C 0
  | some y => t.O y

def step (x : t.St) (letter : Fin 2) : t.St :=
  if x.val < t.L then
    if letter = a then t.C (x.val+1) else x
  else if x.val < t.L+t.D then
    if letter = a then
      if t.active (x.val-t.L) then t.O 0 else t.C 0
    else t.G ((x.val-t.L+1)%t.D)
  else
    if letter = a then t.outer (x.val-(t.L+t.D))
    else t.O ((x.val-(t.L+t.D)+1)%t.D)

abbrev go (x : t.St) (w : Word) := run t.step x w
theorem app (x : t.St) (v w : Word) :
    t.go x (v++w) = t.go (t.go x v) w := List.foldl_append

@[simp] theorem gate (x : t.St) (u : Nat) :
    t.go x (block u) = t.step (t.go x (clock u)) a := t.app x _ _

theorem lab_lt {x : Nat} (hx : x < t.n) : (t.lab x).val = x :=
  Nat.mod_eq_of_lt hx

theorem cases_st (x : t.St) :
    (∃ i < t.L, x = t.C i) ∨ (∃ i < t.D, x = t.G i) ∨ ∃ i < t.D, x = t.O i := by
  have hn := t.hn
  have hx := x.isLt
  by_cases e : x.val < t.L
  · left
    refine ⟨x.val,e,?_⟩
    exact Fin.ext (t.lab_lt hx).symm
  right
  by_cases f : x.val < t.L+t.D
  · left
    refine ⟨x.val-t.L,by omega,?_⟩
    unfold G
    rw [Nat.add_sub_of_le (by omega : t.L ≤ x.val)]
    exact Fin.ext (t.lab_lt hx).symm
  right
  refine ⟨x.val-(t.L+t.D),by omega,?_⟩
  unfold O
  rw [Nat.add_sub_of_le (by omega : t.L+t.D ≤ x.val)]
  exact Fin.ext (t.lab_lt hx).symm

theorem chain {i : Nat} (hi : i < t.L) (l : Fin 2) :
    t.step (t.C i) l = if l=a then t.C (i+1) else t.C i := by
  have := t.hn
  have eq : (t.C i).val=i := t.lab_lt (by omega)
  simp only [step,eq,if_pos hi]

theorem end_chain : t.C t.L=t.G 0 := rfl

theorem guard {i : Nat} (hi : i < t.D) (l : Fin 2) :
    t.step (t.G i) l = if l=a then (if t.active i then t.O 0 else t.C 0)
      else t.G ((i+1)%t.D) := by
  have hn := t.hn
  have eq : (t.G i).val=t.L+i := t.lab_lt (by omega)
  simp only [step,eq,if_neg (by omega : ¬ t.L+i<t.L),
    if_pos (by omega : t.L+i<t.L+t.D),Nat.add_sub_cancel_left]

theorem outside {i : Nat} (hi : i < t.D) (l : Fin 2) :
    t.step (t.O i) l = if l=a then t.outer i else t.O ((i+1)%t.D) := by
  have hn := t.hn
  have eq : (t.O i).val=t.L+t.D+i := t.lab_lt (by omega)
  simp only [step,eq,if_neg (by omega : ¬t.L+t.D+i<t.L),
    if_neg (by omega : ¬t.L+t.D+i<t.L+t.D),Nat.add_sub_cancel_left]

theorem chain_clock {i : Nat} (hi : i < t.L) (u : Nat) :
    t.go (t.C i) (clock u) = t.C i := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [show clock (u+1)=clock u++[b] from List.replicate_succ',t.app,ih]
    change t.step (t.C i) b = _
    rw [t.chain hi,if_neg (by decide : b≠a)]

theorem guard_clock {i : Nat} (hi : i < t.D) (u : Nat) :
    t.go (t.G i) (clock u) = t.G ((i+u)%t.D) := by
  have pd : 0 < t.D := by have := t.size; omega
  induction u with
  | zero => rw [Nat.add_zero,Nat.mod_eq_of_lt hi]; rfl
  | succ u ih =>
    rw [show clock (u+1)=clock u++[b] from List.replicate_succ',t.app,ih]
    change t.step _ b = _
    rw [t.guard (Nat.mod_lt _ pd), if_neg (by decide : b≠a),Nat.mod_add_mod,Nat.add_assoc]

theorem outer_clock {i : Nat} (hi : i < t.D) (u : Nat) :
    t.go (t.O i) (clock u) = t.O ((i+u)%t.D) := by
  have pd : 0 < t.D := by have := t.size; omega
  induction u with
  | zero => rw [Nat.add_zero,Nat.mod_eq_of_lt hi]; rfl
  | succ u ih =>
    rw [show clock (u+1)=clock u++[b] from List.replicate_succ',t.app,ih]
    change t.step _ b = _
    rw [t.outside (Nat.mod_lt _ pd), if_neg (by decide : b≠a),Nat.mod_add_mod,Nat.add_assoc]

theorem chain_block {i : Nat} (hi : i < t.L) (u : Nat) :
    t.go (t.C i) (block u) = t.C (i+1) := by
  rw [t.gate,t.chain_clock hi,t.chain hi,if_pos rfl]

theorem guard_block (u : Nat) :
    t.go (t.G 0) (block u) =
      if t.active (u%t.D) then t.O 0 else t.C 0 := by
  have pd : 0 < t.D := by have := t.size; omega
  rw [t.gate,t.guard_clock pd,Nat.zero_add,t.guard (Nat.mod_lt _ pd),if_pos rfl]

theorem outer_block {i : Nat} (hi : i < t.m) (u : Nat) :
    t.go (t.O i) (block u) = t.outer (u%t.D+i) := by
  have sz := t.size
  have pd : 0 < t.D := by omega
  rw [t.gate,t.outer_clock (by omega),t.outside (Nat.mod_lt _ pd),if_pos rfl]
  unfold outer read
  simp only [Nat.mod_mod,Nat.mod_add_mod,Nat.add_comm i u]

end Layout
end IntervalAvoidance
