import GateCharge

/-! The two sides of a column are identified by their cumulative covering counts at straight steps. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

def UpperEmpty (r : Road) (k : Nat) :=
  ∀ i, i<r.len → r.straight i → r.traceAt k i = r.around k 0

def LowerEmpty (r : Road) (k : Nat) :=
  ∀ i, i<r.len → r.straight i →
    r.traceAt k i = r.around k 0 + if k≤i then 1 else 0

def InRun (r : Road) (j k : Nat) :=
  ∀ i, i<r.len → r.straight i → (j≤i ↔ k≤i)

theorem InRun.symm (h : r.InRun j k) : r.InRun k j := fun _ m p => (h _ m p).symm
theorem InRun.trans (h : r.InRun j k) (f : r.InRun k n) : r.InRun j n :=
  fun _ m p => (h _ m p).trans (f _ m p)

theorem across_run (t : ¬r.straight i) : r.InRun i (i+1) := by
  intro j _ p
  have : i≠j := by rintro rfl;contradiction
  omega

theorem Core.nonempty (c : r.Core) (u : 0<k) (v : k<r.len) : ¬r.UpperEmpty k := by
  intro h
  have q : r.EqualWind k 0 := by
    apply c.trace_eq (Nat.le_of_lt v) (Nat.zero_le _) (z:=r.around k 0-r.lid 0)
    intro i l p
    have a := c.good.shadow_free c.active i l p
    rw [h i l p,traceAt,if_pos (Nat.zero_le _)]
    unfold shadow at a
    rw [a,Int.zero_add]
  have := c.on_edge (Nat.le_of_lt v) q
  omega

theorem Core.carry_lower (c : r.Core) (u : 0<j) (v : j<r.len) (x : 0<k) (y : k<r.len)
    (f : r.InRun j k) (e : r.EqualWind j k) (h : r.LowerEmpty j) : r.LowerEmpty k := by
  have a := c.index_eq c.ends.1 c.first (Nat.le_of_lt v)
  have b := c.index_eq c.ends.1 c.first (Nat.le_of_lt y)
  rw [e _ c.ends.1 c.first,h _ c.ends.1 c.first,if_neg (by omega)] at a
  rw [traceAt,if_neg (by omega),total_step,total] at b
  intro i l p
  have t := c.index_eq l p (Nat.le_of_lt v)
  have w := c.index_eq l p (Nat.le_of_lt y)
  rw [e _ l p,h _ l p] at t
  have z := f i l p
  split <;> split at t <;> omega

theorem previous (r : Road) (u : 0<k) (f : r.straight 0) :
    ∃ j, j<k ∧ r.straight j ∧ r.InRun (j+1) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases p : r.straight k
    · exact ⟨k,Nat.lt_succ_self _,p,fun _ _ _ => Iff.rfl⟩
    have w : 0<k := Nat.pos_of_ne_zero (fun e => p (e.symm ▸ f))
    obtain ⟨j,l,t,q⟩ := ih w
    exact ⟨j,by omega,t,q.trans (across_run p)⟩

theorem following (r : Road) (v : k<r.len) (f : r.straight (r.len-1)) :
    ∃ j, k≤j ∧ j<r.len ∧ r.straight j ∧ r.InRun k j := by
  suffices ∀ i, k≤i → i<r.len → r.straight i →
      ∃ j, k≤j ∧ j<r.len ∧ r.straight j ∧ r.InRun k j from this _ (by omega) (by omega) f
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro b t s
    by_cases z : ∃ j, k≤j ∧ j<i ∧ r.straight j
    · obtain ⟨j,l,m,p⟩ := z
      exact ih j m l (by omega) p
    refine ⟨i,b,t,s,?_⟩
    intro j _ h
    exact ⟨fun u => Nat.le_of_not_gt (fun y => z ⟨j,u,y,h⟩),Nat.le_trans b⟩

end Morgan.Bank.Road
