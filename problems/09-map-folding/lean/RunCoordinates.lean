import WindowCuts

/-! Follow two coordinates while scanning the ranks. Only a wall of
the corresponding run can change a coordinate. At such a wall
the other coordinate has a prescribed value. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l m x y : Nat}

def runCount (r : Road) (i j z : Nat) :=
  insideSum (r.coverage z) (j+1) - insideSum (r.coverage z) (i+1)

def runValue (r : Road) (i j k : Nat) :=
  r.wind k i - r.wind k j

theorem runCount_zero (r : Road) (i j : Nat) : r.runCount i j 0=0 := by
  have e : ∀ n, insideSum (r.coverage 0) (n+1)=0 := by
    intro n
    apply inside_nil (Nat.succ_pos _)
    intro k _ _
    simp [coverage,rowTerm,bit]
  rw [runCount,e,e,Int.sub_zero]

theorem Core.upper_count (c : r.Core) (s : r.successive i j)
    (u : 0<k) (v : k<r.len) (d : r.Beside z k a)
    (b : r.coverage z k=r.lid k ∨ k≤i ∨ j<k) :
    r.runCount i j z = r.runValue i j k := by
  obtain ⟨e,l,g,f,_⟩ := s
  have h := c.index_eq (Nat.lt_trans e l) g (Nat.le_of_lt v)
  have t := c.index_eq l f (Nat.le_of_lt v)
  rw [runCount,d.prefix c.good u v l,d.prefix c.good u v (Nat.lt_trans e l),
    insideSum,insideSum,runValue]
  rw [traceAt] at h t
  (repeat' first | split | split at h | split at t) <;> omega

theorem Good.after_wall (g : r.Good) (u : k≤r.len) (a : Bool) :
    r.Beside (r.wall k a+1) k a := by
  intro j _ l b d
  have := g.ne (a:=b) (b:=a) (Nat.le_of_lt l) u d
  unfold bit
  split <;> split <;> omega

theorem Good.upper_gap (g : r.Good) (v : k<r.len) :
    ∃ z a, r.Beside z k a ∧ r.coverage z k=r.lid k := by
  have h := g.ne (a:=false) (b:=true) (Nat.le_of_lt v) (Nat.le_of_lt v)
    (.inr (by decide))
  cases t : r.dir k
  · by_cases q : r.wall k false < r.wall k true
    · refine ⟨_,_,Beside.at_wall r k false,?_⟩
      simp [coverage,rowTerm,bit,lid,t,show ¬ r.wall k true < r.wall k false by omega]
    refine ⟨_,_,Beside.at_wall r k true,?_⟩
    simp [coverage,rowTerm,bit,lid,t,q]
  by_cases q : r.wall k true < r.wall k false
  · refine ⟨_,_,Beside.at_wall r k false,?_⟩
    change (if r.dir k=r.face k then (1:Int) else -1)*bit (r.wall k true) (r.wall k false)
      - (if r.dir k=r.face k then (1:Int) else -1)*bit (r.wall k false) (r.wall k false)
      = r.lid k
    simp [bit,face,q,lid,t]
  refine ⟨_,_,Beside.at_wall r k true,?_⟩
  change (if r.dir k=r.face k then (1:Int) else -1)*bit (r.wall k true) (r.wall k true)
    - (if r.dir k=r.face k then (1:Int) else -1)*bit (r.wall k false) (r.wall k true)
    = r.lid k
  simp [bit,face,q,lid,t,show r.wall k false < r.wall k true by omega]

theorem runCount_change (r : Road) (l : i<j)
    (h : r.runCount i j z≠r.runCount i j (z+1)) :
    ∃ k, i<k ∧ k≤j ∧ ∃ a, r.wall k a=z := by
  apply Classical.byContradiction
  intro no
  apply h
  have w (k : Nat) (e : i<k) (t : k≤j) :
      r.coverage z k = r.coverage (z+1) k := by
    have b (a : Bool) : bit (r.wall k a) z=bit (r.wall k a) (z+1) := by
      have q : r.wall k a≠z := fun d => no ⟨k,e,t,a,d⟩
      unfold bit
      split <;> split <;> omega
    simp only [coverage,rowTerm,b]
  suffices ∀ n, i≤n → n≤j → r.runCount i n z=r.runCount i n (z+1) from
    this _ (Nat.le_of_lt l) (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro a _; rw [Nat.eq_zero_of_le_zero a]; simp [runCount]
  | succ n ih =>
    intro a b
    by_cases y : i=n+1
    · rw [y]; simp [runCount]
    have t := ih (by omega) (by omega)
    unfold runCount insideSum at t ⊢
    rw [total_step _ (n+1),total_step (r.coverage (z+1)) (n+1),w (n+1) (by omega) b]
    omega

#print axioms Core.upper_count
end Morgan.Bank.Road
