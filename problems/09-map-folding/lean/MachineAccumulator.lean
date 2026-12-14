import MachineTerms

/-! Registers k through k+3 hold a partial sum, the number of terms
left, the index, and the next summand. A new summand may use further
tracks internally. It restores those tracks when it returns. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
variable {X : Type} {B a u i w : X → Nat} {ρ : X → Bank} {k : Nat} {L : Nat → Nat}

def progress (m : Bank) (k n i a : Nat) :=
  ((m.set k a).set (k+1) (n-i)).set (k+2) i

def bindLoc (k : Nat) (L : Nat → Nat) : Nat → Nat
  | 0 => k+2
  | i+1 => L i

theorem Uses.bind (h : Uses L k) : Uses (bindLoc k L) (k+3) := by
  rintro (_|i)
  · exact Nat.lt_succ_self _
  · exact h.next.next.next i

theorem view_progress (m : Bank) (v : Uses L k) (n j a : Nat) :
    (progress m k n j a).view (bindLoc k L) = (m.view L).push j := by
  have back : (progress m k n j a).view L = m.view L := by
    rw [progress,Bank.view_set _ v.next.next,Bank.view_set _ v.next,Bank.view_set _ v]
  unfold Bank.view State.push
  congr 1
  funext i
  cases i with
  | zero => exact Bank.at_set _ _ _
  | succ l => exact congrArg (fun s => s.reg l) back

theorem progress_begin (m : Bank) (ha : m.reg k = 0) (hi : m.reg (k+2) = 0) (n : Nat) :
    m.set (k+1) n = progress m k n 0 0 := by
  rw [progress,Bank.restore ha,Nat.sub_zero,Bank.restore (show (m.set (k+1) n).reg (k+2) = 0 by
    simp [hi])]

theorem progress_end (m : Bank) (ht : m.reg (k+1) = 0) (hi : m.reg (k+2) = 0) (n z : Nat) :
    (progress m k n n z).set (k+2) 0 = m.set k z := by
  rw [progress,Nat.sub_self,Bank.set_twice]
  rw [Bank.restore (show (m.set k z).reg (k+1) = 0 by simp [ht])]
  exact Bank.restore (by simp [hi])

theorem Limited.progress (lim : Limited B ρ) (k : Nat)
    (n' : PBound B u) (j' : PBound B i) (z' : PBound B a) :
    Limited B (fun x => TapeMachine.progress (ρ x) k (u x) (i x) (a x)) :=
  ((lim.set k z').set (k+1) (n'.mono (v := fun x => u x-i x)
    (fun _ => Nat.sub_le _ _))).set (k+2) j'

theorem Fresh.progress (free : Fresh ρ k) (u i a : X → Nat) :
    Fresh (fun x => TapeMachine.progress (ρ x) k (u x) (i x) (a x)) (k+3) :=
  ((free.set (Nat.le_refl _) a).set (Nat.le_refl _) (fun x => u x - i x)).set (Nat.le_refl _) i

theorem advance_sum (m : Bank) (n j a v : Nat) (z : m.reg (k+3) = 0) :
    let r := (progress m k n j a).set (k+3) v
    let s := (r.set k (r.reg k + r.reg (k+3))).set (k+3) 0
    let y := s.set (k+2) (s.reg (k+2)+1)
    y.set (k+1) (y.reg (k+1)-1) = progress m k n (j+1) (a+v) := by
  simp [progress,Nat.sub_sub]
  simp only [Bank.set,Bank.mk.injEq,true_and]
  funext i
  by_cases e : i = k
  · simp [e]
  by_cases l : i = k+1
  · simp [l]
  by_cases r : i = k+2
  · simp [r]
  by_cases d : i = k+3
  · simp [d,z]
  simp [e,l,r,d]

theorem Works.advance (free : Fresh ρ k) (lim : Limited B ρ)
    (n' : PBound B u) (j' : PBound B i) (z' : PBound B a) (c' : PBound B w) :
    Works B (fun x => (progress (ρ x) k (u x) (i x) (a x)).set (k+3) (w x))
      (fun x => progress (ρ x) k (u x) (i x+1) (a x+w x)) := by
  have hm := (lim.progress k n' j' z').set (k+3) c'
  have ne : k ≠ k+3 := by omega
  have move := Works.adjust true ne (hm.reg k) (hm.reg (k+3))
  have mid := (hm.set k ((hm.reg k).add (hm.reg (k+3)))).set (k+3) (PBound.kon B 0)
  have next := mid.set (k+2) ((mid.reg (k+2)).add (PBound.kon B 1))
  have fall := (next.reg (k+1))
  apply ((move.seq (Works.inc (mid.reg (k+2)))).seq (Works.dec fall)).congr
  intro x
  exact advance_sum _ _ _ _ _ (free x (k+3) (by omega))

end ThreeRows.Bounded.Tableau.TapeMachine
