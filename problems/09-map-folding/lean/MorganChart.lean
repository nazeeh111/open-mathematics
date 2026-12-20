import Std

/-! Finite tabulation of the branching recurrence in Morgan, Chapter 4.
Each row is a port. Each alternative records a locally checked edge
and the remaining ports to be filled. Empty child lists give leaves. -/
namespace Morgan
variable {n : Nat}

structure Rule (n : Nat) where
  enabled : Bool
  children : List (Fin n)
abbrev Chart (n : Nat) := Fin n → List (Rule n)

inductive Derives (g : Chart n) : Fin n → Prop where
  | node {i r} : r ∈ g i → r.enabled = true →
      (∀ j ∈ r.children, Derives g j) → Derives g i

abbrev Table (n : Nat) := Vector Bool n

def step (g : Chart n) (t : Table n) : Table n :=
  Vector.ofFn fun i => t.get i || (g i).any fun r =>
    r.enabled && r.children.all (fun j => t.get j)

def run (g : Chart n) : Nat → Table n
  | 0 => Vector.replicate n false
  | k+1 => step g (run g k)

variable (g : Chart n)

theorem update (t : Table n) (i : Fin n) :
    (step g t).get i = true ↔ t.get i = true ∨
    ∃ r ∈ g i, r.enabled = true ∧ ∀ j ∈ r.children, t.get j = true := by
  simp [step,Vector.get,List.any_eq_true,List.all_eq_true]

theorem sound (k : Nat) (i : Fin n) (h : (run g k).get i = true) : Derives g i := by
  induction k generalizing i with
  | zero => simp [run,Vector.get] at h
  | succ k ih =>
    rcases (update g _ i).mp h with old|⟨r,mem,on,sub⟩
    · exact ih i old
    · exact .node mem on fun j hj => ih j (sub j hj)

def weight (t : Table n) := ((List.finRange n).filter fun i => t.get i).length

theorem grows (t : Table n) (ne : step g t ≠ t) :
    weight t < weight (step g t) := by
  have sub : ((List.finRange n).filter fun i => t.get i).Sublist
      ((List.finRange n).filter fun i => (step g t).get i) :=
    by
      generalize List.finRange n = l
      induction l with
      | nil => exact .slnil
      | cons i l ih =>
        by_cases h : t.get i = true
        · have h' := (update g t i).mpr (.inl h)
          simp only [List.filter_cons,h,h',if_true]
          exact .cons₂ i ih
        · simp only [List.filter_cons,if_neg h]
          split
          · exact .cons i ih
          · exact ih
  apply Nat.lt_of_not_ge
  intro h
  have e := sub.eq_of_length_le h
  apply ne
  apply Vector.ext
  intro i hi
  let j : Fin n := ⟨i,hi⟩
  have q := congrArg (fun l : List (Fin n) => j ∈ l) e
  have mem : j ∈ List.finRange n := List.mem_ofFn.mpr ⟨j,rfl⟩
  simp only [List.mem_filter,mem,true_and] at q
  change (step g t).get j = t.get j
  exact Bool.eq_iff_iff.mpr (Iff.of_eq q.symm)

theorem stable : step g (run g n) = run g n := by
  have bound (k : Nat) : step g (run g k) ≠ run g k → k < weight (run g (k+1)) := by
    induction k with
    | zero => intro ne; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (grows g _ ne)
    | succ k ih =>
      intro ne
      have prev : step g (run g k) ≠ run g k := by
        intro h
        apply ne
        rw [run,h,h]
      exact Nat.lt_of_le_of_lt (ih prev) (grows g _ ne)
  apply Classical.byContradiction
  intro ne
  have h := bound n ne
  unfold weight at h
  have e := List.length_filter_le (fun i => (run g (n+1)).get i) (List.finRange n)
  simp only [List.length_finRange] at e
  exact Nat.not_lt.mpr e h

theorem exact_chart (i : Fin n) : (run g n).get i = true ↔ Derives g i := by
  refine ⟨sound g n i,fun h => ?_⟩
  induction h with
  | @node i r m on _ ih =>
    have p := (update g (run g n) i).mpr (.inr ⟨r,m,on,ih⟩)
    rwa [stable] at p

/-- A possible root lists all its ports. A singleton is encoded by an
enabled root with no ports. -/
def accepts (roots : List (Rule n)) :=
  let t := run g n
  roots.any fun r => r.enabled && r.children.all (fun i => t.get i)

theorem accepts_iff (roots : List (Rule n)) :
    accepts g roots = true ↔
    ∃ r ∈ roots, r.enabled = true ∧ ∀ i ∈ r.children, Derives g i := by
  simp [accepts,List.any_eq_true,List.all_eq_true,exact_chart]

/-- Full scans, charging one per rule and one per child lookup.
This counts visits after the chart has been materialized. -/
def visits (rs : List (Rule n)) :=
  (rs.map (fun r => 1 + r.children.length)).sum

def roundVisits := ((List.finRange n).map fun i => 1 + visits (g i)).sum

def counted : Nat → Table n × Nat
  | 0 => (Vector.replicate n false,n)
  | k+1 =>
    let (t,c) := counted k
    (step g t,c + roundVisits g)

theorem counted_eq (k : Nat) :
    counted g k = (run g k,n + k * roundVisits g) := by
  induction k with
  | zero => simp [counted,run]
  | succ k ih => simp [counted,run,ih,Nat.succ_mul,Nat.add_assoc]

theorem scan_bound {α : Type} (l : List α) (f : α → Nat) (b : Nat)
    (h : ∀ i ∈ l, f i ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih fun i hi => h i (by simp [hi])) (h a (by simp))

theorem work (m d : Nat) (rows : ∀ i, (g i).length ≤ m)
    (degree : ∀ i, ∀ r ∈ g i, r.children.length ≤ d) :
    (counted g n).2 ≤ n + n * (n * (1 + m * (1+d))) := by
  rw [counted_eq]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left n ?_) _
  unfold roundVisits
  have aux (i : Fin n) : 1 + visits (g i) ≤ 1 + m * (1+d) := by
    refine Nat.add_le_add_left (Nat.le_trans ?_ (Nat.mul_le_mul_right _ (rows i))) _
    exact scan_bound _ _ _ fun r hr => Nat.add_le_add_left (degree i r hr) _
  simpa using scan_bound (List.finRange n) (fun i => 1 + visits (g i))
    (1+m*(1+d)) (fun i _ => aux i)

#print axioms accepts_iff
#print axioms work
end Morgan
