import MachineTracks
import MachineScans

/-! One-tape implementations of register operations. All operations
begin and end with the head on the leftmost square. The step counts
are independent of the contents of any other tracks. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Block

variable {n k j t d : Nat} {m : Bank} {b : Nat → Bool}

def present (k : Nat) (c : Cell n) := c.read k
def occupied (c : Cell n) := c.source.isSome
def mark (k : Nat) (v : Bool) (c : Cell n) (_ : Bool) := c.write k v

theorem present_eq (h : k < n) (m : Bank) (i : Nat) :
    present k (m.atCell n i) = decide (i < m.reg k) := m.read h i

theorem register_end (hk : k < n) :
    Executes (seek (present k)) b t (m.start n) (2*m.reg k+1) ⟨m.reg k,m.atCell n⟩ := by
  apply seek_right
  · intro i hi
    simp [present_eq hk,hi]
  · simp [present_eq hk]

def fill (test : Cell n → Bool) (k : Nat) (v : Bool) :=
  (scan test (mark k v)).seq (back Cell.origin)

theorem fill_to {test : Cell n → Bool} {u : Nat} {v : Bool}
    (go : ∀ i, i < d → test (m.atCell n i) = true)
    (endAt : test (m.atCell n d) = false)
    (update : ∀ i, i < d → v = decide (i < u))
    (outside : ∀ i, d ≤ i → (i < m.reg k ↔ i < u)) :
    Executes (fill test k v) b t (m.start n) (4*d+2) ((m.set k u).start n) := by
  rw [show 4*d+2 = 2*d+1+(2*d+1) by omega]
  apply Executes.seq _ (back_home ((m.set k u).origin n))
  apply scan_right go endAt
  · intro i hi
    rw [update i hi]
    exact Bank.write _ _ _ _ _
  · exact fun i hi => Bank.equal_cell (outside i hi)

theorem clear (hk : k < n) :
    Executes (fill (present k) k false) b t (m.start n) (4*m.reg k+2) ((m.set k 0).start n) := by
  apply fill_to
  · intro i hi
    simp [present_eq hk,hi]
  · simp [present_eq hk]
  · simp
  · intro i hi
    omega

theorem copy (hj : j < n) (empty : m.reg k = 0) :
    Executes (fill (present j) k true) b t (m.start n) (4*m.reg j+2)
      ((m.set k (m.reg j)).start n) := by
  apply fill_to
  · intro i hi
    simp [present_eq hj,hi]
  · simp [present_eq hj]
  · intro i hi
    simp [hi]
  · intro i hi
    omega

theorem length (empty : m.reg k = 0) :
    Executes (fill occupied k true) b t (m.start n) (4*m.input.size+2)
      ((m.set k m.input.size).start n) := by
  apply fill_to
  · intro i hi
    simp [occupied,Bank.atCell,hi]
  · simp [occupied,Bank.atCell]
  · intro i hi
    simp [hi]
  · intro i hi
    omega

def inc (n k : Nat) : Block (Cell n) :=
  ((seek (present k)).seq (one (mark k true) .stay)).seq (back Cell.origin)

theorem increment (hk : k < n) :
    Executes (inc n k) b t (m.start n) (4*m.reg k+3) ((m.set k (m.reg k+1)).start n) := by
  rw [show 4*m.reg k+3 = 2*m.reg k+1+1+(2*m.reg k+1) by omega]
  apply Executes.seq _ (back_home ((m.set k (m.reg k+1)).origin n))
  apply Executes.seq (register_end hk)
  have h := Bank.edit_one (m := m) (n := n) (k := k) (i := m.reg k)
    (m.reg k+1) (fun j hj => by omega)
  rw [decide_eq_true (by omega : m.reg k < m.reg k+1)] at h
  rw [← h]
  exact executes_one (mark k true) .stay

def dec (n k : Nat) : Block (Cell n) :=
  (((seek (present k)).seq (walk .left)).seq (one (mark k false) .stay)).seq (back Cell.origin)

theorem decrement (hk : k < n) :
    Executes (dec n k) b t (m.start n) (2*m.reg k+1+1+1+(2*(m.reg k-1)+1))
      ((m.set k (m.reg k-1)).start n) := by
  apply Executes.seq _ (back_home ((m.set k (m.reg k-1)).origin n))
  apply Executes.seq ((register_end hk).seq (executes_walk .left))
  have h := Bank.edit_one (m := m) (n := n) (k := k) (i := m.reg k - 1)
    (m.reg k - 1) (fun j hj => by omega)
  rw [decide_eq_false (Nat.lt_irrefl _)] at h
  rw [← h]
  exact executes_one (mark k false) .stay

end ThreeRows.Bounded.Tableau.TapeMachine
