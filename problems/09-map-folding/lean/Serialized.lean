import PhysicalGrid

/-!
From the two Boolean functions of the physical model to the explicit
5n-3 bits, east then south at each row-major cell. In particular the
last cell of either of the first two rows writes just its south bit.
-/

namespace ThreeRows.Physical
open MapFolding

def digit (mountain : Bool) : Nat := if mountain then 0 else 1

def eastBit {n} (m : Assignment n) (r c : Nat) : Bool :=
  if h : r < 3 ∧ c < n-1 then m.verticalMountain (⟨r,h.1⟩,⟨c,h.2⟩) else false

def southBit {n} (m : Assignment n) (r c : Nat) : Bool :=
  if h : r < 2 ∧ c < n then m.horizontalMountain (⟨r,h.1⟩,⟨c,h.2⟩) else false

def inRow {n} (m : Assignment n) (r offset : Nat) : Bool :=
  if r < 2 then
    if offset%2 = 0 ∧ offset/2+1 < n then eastBit m r (offset/2)
    else southBit m r (offset/2)
  else eastBit m r offset

def serialize {n} (m : Assignment n) : Array Nat :=
  Array.ofFn (fun i : Fin (5*n-3) => digit (inRow m (i.val/(2*n-1)) (i.val%(2*n-1))))

theorem bit_count {n} (m : Assignment n) : (serialize m).size = 5*n-3 := by
  simp [serialize]

theorem binary {n} (m : Assignment n) : ∀ b ∈ serialize m, b = 0 ∨ b = 1 := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hb
  simp only [serialize,Array.getElem_ofFn,digit]
  split <;> simp

variable {n : Nat}

theorem bit_read (m : Assignment n) (r z : Nat) (hz : z < 2*n-1)
    (hk : r*(2*n-1)+z < 5*n-3) :
    ((serialize m)[r*(2*n-1)+z]! == 0) = inRow m r z := by
  have p : 0 < 2*n-1 := by omega
  have bound : r*(2*n-1)+z < (serialize m).size := by rwa [bit_count]
  simp only [getElem!_pos,bound]
  simp only [serialize,Array.getElem_ofFn]
  have q : (r*(2*n-1)+z)/(2*n-1) = r := by
    rw [Nat.add_comm,Nat.mul_comm r,Nat.add_mul_div_left _ _ p,
      Nat.div_eq_of_lt hz,Nat.zero_add]
  have a : (r*(2*n-1)+z)%(2*n-1) = z := by
    rw [Nat.add_comm,Nat.mul_comm r,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
  rw [q,a]
  cases inRow m r z <;> rfl

theorem horizontal_read (m : Assignment n) (r : Fin 2) (c : Fin n) :
    (readLabels n (serialize m)).horizontalMountain (r,c) = m.horizontalMountain (r,c) := by
  let z := 2*c.val + (if c.val+1 < n then 1 else 0)
  have h : z < 2*n-1 ∧ z/2 = c.val ∧ ¬(z%2 = 0 ∧ z/2+1 < n) := by
    unfold z; split <;> omega
  have bound : r.val*(2*n-1)+z < 5*n-3 := by
    have hr : r.val = 0 ∨ r.val = 1 := by omega
    rcases hr with hr|hr <;> rw [hr] <;> omega
  simp only [readLabels,Nat.add_assoc]
  rw [bit_read m r.val z h.1 bound,inRow,if_pos r.isLt,if_neg h.2.2,h.2.1]
  simp [southBit]

theorem vertical_read (m : Assignment n) (r : Fin 3) (c : Fin (n-1)) :
    (readLabels n (serialize m)).verticalMountain (r,c) = m.verticalMountain (r,c) := by
  let z := if r.val < 2 then 2*c.val else c.val
  have h : z < 2*n-1 := by unfold z; split <;> omega
  have bound : r.val*(2*n-1)+z < 5*n-3 := by
    have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by omega
    unfold z
    rcases hr with hr|hr|hr <;> rw [hr] <;> split <;> omega
  simp only [readLabels]
  rw [bit_read m _ _ h bound,inRow]
  by_cases hr : r.val < 2
  · have t : z%2 = 0 ∧ z/2+1 < n := by unfold z; rw [if_pos hr]; omega
    have d : z/2 = c.val := by unfold z; rw [if_pos hr]; omega
    rw [if_pos hr,if_pos t,d]
    simp [eastBit]
  · rw [if_neg hr,show z = c.val by unfold z; rw [if_neg hr]]
    simp [eastBit]

/-- Decoding the output bit string recovers the given assignment. -/
theorem round_trip (m : Assignment n) : readLabels n (serialize m) = m := by
  have h : (readLabels n (serialize m)).horizontalMountain = m.horizontalMountain := by
    funext a; exact horizontal_read m a.1 a.2
  have v : (readLabels n (serialize m)).verticalMountain = m.verticalMountain := by
    funext a; exact vertical_read m a.1 a.2
  have ext (a b : Assignment n) (hh : a.horizontalMountain = b.horizontalMountain)
      (vv : a.verticalMountain = b.verticalMountain) : a = b := by
    cases a; cases b; simp_all only [Assignment.mk.injEq, and_self]
  exact ext _ _ h v

theorem width_read (hn : 0 < n) (m : Assignment n) : ((serialize m).size + 3) / 5 = n := by
  rw [bit_count]
  omega

end ThreeRows.Physical
