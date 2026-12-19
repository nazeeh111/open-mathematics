import Budget
import Realization

/-!
From one aggregate inequality for a finite distribution on schedules to
an ordinary code at the prescribed length. We use natural weights on
the schedules so that the calculation has no rounding of the average.
-/
namespace C7.Across
open Seven Seven.Template
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

variable {Ω A N C R L I O : Type}

theorem vacant {u v : Row} (h : free u = u.length) (same : u.length = v.length) :
    touch u v ∧ touch v u := by
  induction u generalizing v with
  | nil =>
    cases v
    · simp [touch]
    · simp at same
  | cons a u ih =>
    cases v with
    | nil => simp at same
    | cons b v =>
      have e : u.length = v.length := Nat.succ.inj same
      cases a with
      | none =>
        have k : free u = u.length := Nat.succ.inj h
        obtain ⟨f,g⟩ := ih k e
        cases b <;> simp [touch,meets,f,g]
      | some x =>
        have p := free_le u
        simp only [free,List.length_cons] at h
        omega

theorem nonempty {d a b : Nat} {s : Rows} (ok : good d s)
    (growth : a^d < score a b s) : ∀ u ∈ s, free u < d := by
  intro u hu
  have k := ok.1 u hu
  have le := free_le u
  by_cases h : free u = u.length
  · have all : ∀ v ∈ s, touch u v ∧ touch v u :=
      fun v hv => vacant h (k.trans (ok.1 v hv).symm)
    cases s with
    | nil => simp at hu
    | cons x t =>
      have ends := List.pairwise_cons.mp ok.2
      rcases List.mem_cons.mp hu with rfl | later
      · cases t with
        | nil =>
          simp [score,price,h,k] at growth
        | cons y t =>
          have m := all y (List.mem_cons_of_mem u (List.mem_cons_self ..))
          exact False.elim (ends.1 y (List.mem_cons_self ..) m.1)
      · have m := all x (List.mem_cons_self ..)
        exact False.elim (ends.1 u later m.2)
  · omega

def weighted (choices : List Ω) (w value : Ω → Nat) :=
  (choices.map fun x => w x * value x).sum

theorem pick {choices : List Ω} {w value : Ω → Nat} {limit : Nat}
    (gain : limit * (choices.map w).sum < weighted choices w value) :
    ∃ x ∈ choices, limit < value x := by
  induction choices with
  | nil => simp [weighted] at gain
  | cons x xs ih =>
    by_cases h : limit < value x
    · exact ⟨x, List.mem_cons_self .., h⟩
    have bound : w x * value x ≤ limit * w x := by
      rw [Nat.mul_comm limit]
      exact Nat.mul_le_mul_left _ (Nat.le_of_not_gt h)
    change limit * (w x + (xs.map w).sum) < w x * value x + weighted xs w value at gain
    rw [Nat.mul_add] at gain
    obtain ⟨y,hy,g⟩ := ih (by omega)
    exact ⟨y, List.mem_cons_of_mem _ hy, g⟩

/-- The tree at each point of the finite distribution may use any
routing and local comparisons satisfying the stated invariants. -/
theorem from_average {d S E K P c m : Nat}
    (plans : List Ω) (w : Ω → Nat)
    (tree : Ω → Delay.Tree A N C R L I O)
    (members : Ω → List A) (encode : Ω → A → Row)
    (unique : ∀ i ∈ plans, (members i).Nodup)
    (size : ∀ i ∈ plans, ∀ x ∈ members i, (encode i x).length = d)
    (scheduled : ∀ i ∈ plans, (tree i).Schedule)
    (localRules : ∀ i ∈ plans, (tree i).Local (fun x y => apart (encode i x) (encode i y)))
    (fixed : ∀ i ∈ plans, ∀ x y,
        (tree i).input x (tree i).root = (tree i).input y (tree i).root)
    (complete : ∀ i ∈ plans, ∀ x y,
        (tree i).output x (tree i).root = (tree i).output y (tree i).root → x = y)
    (pos : 0 < S) (period : 10^40 ≤ m) (length : 5*d ≤ 10^28*S)
    (rate : Marked.base ≤ c) (small : c ≤ 4*Marked.base)
    (poly : (S+1)^P ≤ 2^S) (ends : E ≤ S) (spares : K ≤ S)
    (total : 0 < (plans.map w).sum)
    (bound : (10^12+1)^((10^24-1)*S) * ((c^5)^d * (plans.map w).sum) ≤
      Budget.loss S E K P * (10^12)^((10^24-1)*S) *
        weighted plans w (fun i => score (c^5) (Marked.base^5) ((members i).map (encode i)))) :
    Code (Marked.smallest c (5*(m*d))) (5*(m*d)) := by
  have bp : 0 < Marked.base := by decide
  have cp := Nat.lt_of_lt_of_le bp rate
  have sizePos : 0 < (c^5)^d := Nat.pow_pos (Nat.pow_pos cp)
  have g := Budget.cleared pos poly ends spares (Nat.mul_pos sizePos total) bound
  rw [← Nat.mul_assoc] at g
  obtain ⟨i, hi, scoreGain⟩ := pick g
  have ok : good d ((members i).map (encode i)) := by
    constructor
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact size i hi x hx
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {x y} h => Delay.Tree.separated (scheduled i hi)
        (localRules i hi) (fixed i hi) (complete i hi) x y h) (unique i hi)
  have win := Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_left ((c^5)^d) (Nat.pow_pos (by decide : 0<2))) scoreGain
  have h := Budget.recurrence period pos length bp cp small scoreGain
  exact Realization.finite_code ok (nonempty ok win) rate h.1 h.2

#print axioms C7.Across.nonempty
#print axioms C7.Across.pick
#print axioms C7.Across.from_average
end C7.Across
