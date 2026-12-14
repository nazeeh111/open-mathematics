import MachineBlocks

/-! A fixed finite number of tracks. A register of value r is
represented by r ones starting at the left endpoint. The alphabet
also records that endpoint, the input symbol, and a witness bit. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Bits

theorem patterns (n : Nat) : FiniteList (Fin n → Bool) := by
  induction n with
  | zero => exact ⟨[fun i => i.elim0],fun f => List.mem_singleton.mpr (funext fun i => i.elim0)⟩
  | succ n ih =>
    apply (FiniteList.bit.pair ih).image (fun a => Fin.cases a.1 a.2)
    intro f
    refine ⟨(f 0,fun i => f i.succ),funext ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

structure Cell (n : Nat) where
  origin : Bool
  source : Option Bool
  guess : Bool
  tracks : Fin n → Bool

theorem cells_finite (n : Nat) : FiniteList (Cell n) := by
  have f := (FiniteList.bit.pair FiniteList.bit.maybe).pair (FiniteList.bit.pair (patterns n))
  exact f.image (fun u => ⟨u.1.1,u.1.2,u.2.1,u.2.2⟩)
    (fun c => ⟨((c.origin,c.source),(c.guess,c.tracks)),rfl⟩)

variable {n : Nat}

def Cell.read (c : Cell n) (k : Nat) := if h : k < n then c.tracks ⟨k,h⟩ else false

def Cell.write (c : Cell n) (k : Nat) (v : Bool) : Cell n :=
  {c with tracks := fun j => if j.val = k then v else c.tracks j}

structure Bank where
  input : Word
  cert : Word
  reg : Nat → Nat

namespace Bank
variable {m : Bank} {k i u : Nat}

def set (m : Bank) (k v : Nat) : Bank :=
  {m with reg := fun j => if j = k then v else m.reg j}

@[simp] theorem input_set (m : Bank) (k v : Nat) : (m.set k v).input = m.input := rfl
@[simp] theorem cert_set (m : Bank) (k v : Nat) : (m.set k v).cert = m.cert := rfl

@[simp] theorem at_set (m : Bank) (k v : Nat) : (m.set k v).reg k = v := if_pos rfl

@[simp] theorem off_set {j : Nat} (h : j ≠ k) : (m.set k u).reg j = m.reg j := if_neg h

theorem reg_set (m : Bank) (k v j : Nat) :
    (m.set k v).reg j = if j = k then v else m.reg j := rfl

@[simp] theorem set_twice (m : Bank) (k v w : Nat) : (m.set k v).set k w = m.set k w := by
  simp [set]
  funext j
  split <;> simp_all

@[simp] theorem set_same (m : Bank) (k : Nat) : m.set k (m.reg k) = m := by
  unfold set
  have e : (fun j => if j = k then m.reg k else m.reg j) = m.reg := by
    funext i
    split <;> simp_all
  rw [e]

theorem restore (h : m.reg k = u) : m.set k u = m := by rw [← h,set_same]

theorem commute (m : Bank) {k j : Nat} (v w : Nat) (h : k ≠ j) :
    (m.set k v).set j w = (m.set j w).set k v := by
  simp only [set,Bank.mk.injEq,true_and]
  funext i
  split <;> split <;> simp_all

def atCell (m : Bank) (n i : Nat) : Cell n :=
  ⟨decide (i=0),m.input[i]?,m.cert[i]?.getD false,fun j => decide (i < m.reg j.val)⟩

def start (m : Bank) (n : Nat) : Head (Cell n) := ⟨0,m.atCell n⟩

theorem origin (m : Bank) (n i : Nat) : (m.atCell n i).origin = decide (i=0) := rfl

theorem read (m : Bank) (hk : k < n) (i : Nat) :
    (m.atCell n i).read k = decide (i < m.reg k) := by simp [Cell.read,hk,atCell]

theorem write (m : Bank) (k v n i : Nat) :
    (m.atCell n i).write k (decide (i < v)) = (m.set k v).atCell n i := by
  simp only [Cell.write,atCell,set,Cell.mk.injEq,true_and]
  funext j
  split <;> simp_all

theorem equal_cell (h : i < m.reg k ↔ i < u) :
    m.atCell n i = (m.set k u).atCell n i := by
  simp only [atCell,set,Cell.mk.injEq,true_and]
  funext j
  split <;> simp_all

theorem edit_one (v : Nat)
    (h : ∀ j, j ≠ i → (j < m.reg k ↔ j < v)) :
    (Head.mk i (m.atCell n)).change ((m.atCell n i).write k (decide (i < v))) .stay =
      ⟨i,(m.set k v).atCell n⟩ := by
  simp only [Head.change,move,Head.mk.injEq,true_and]
  funext j
  by_cases e : j = i
  · subst j
    rw [if_pos rfl,write]
  · rw [if_neg e]
    exact equal_cell (h _ e)

end Bank
end ThreeRows.Bounded.Tableau.TapeMachine
