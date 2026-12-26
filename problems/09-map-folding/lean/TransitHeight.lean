import TransitSigns

/-! Compute the level before any straight step of a visible arc.
A step with no transits has the base level of its own direction
in either traversal. -/
namespace Morgan.Bank.Road
open Comb Sweep Arches DiskWords

variable {r : Road} {i j k : Nat}

def signal (r : Road) (i k : Nat) : Int :=
  if i%2=k%2 then
    if r.lo i < r.lo k ∧ r.hi k < r.hi i ∧ r.lo (i+1) < r.lo (k+1) ∧
        r.hi (k+1) < r.hi (i+1) ∨
        r.lo i < r.lo (k+1) ∧ r.hi (k+1) < r.hi i ∧ r.lo (i+1) < r.lo k ∧
        r.hi k < r.hi (i+1) then r.weight k else 0
  else 0

theorem signal_on (s : r.transit i k) : r.signal i k = r.weight k := by
  have h := s.2
  unfold spans contains at h
  unfold signal
  rw [if_pos s.1,if_pos]
  rcases h with ⟨⟨a,b⟩,d,e⟩|⟨⟨a,b⟩,d,e⟩
  · exact .inl ⟨a,b,d,e⟩
  exact .inr ⟨a,b,d,e⟩

theorem signal_off (s : ¬r.transit i k) : r.signal i k = 0 := by
  unfold signal
  split
  next p =>
    split
    next h =>
      apply False.elim
      apply s
      refine ⟨p,?_⟩
      rcases h with ⟨a,b,d,e⟩|⟨a,b,d,e⟩
      · exact .inl ⟨⟨a,b⟩,d,e⟩
      exact .inr ⟨⟨a,b⟩,d,e⟩
    rfl
  rfl

theorem Good.bill_eq (g : r.Good) (l : i < r.len) (p : r.straight i)
    (h : k<i) : r.bill i k = -(r.paint i * r.signal i k) := by
  by_cases d : k+1<i
  · by_cases b : r.transit i k
    · rw [signal_on b]
      exact g.value l d p b.1.symm b.2
    rw [signal_off b,g.dead l d p b,Int.mul_zero,Int.neg_zero]
  have f : i%2 ≠ k%2 := by omega
  simp [bill,Board.crossings,f.symm,signal,f]

theorem Good.amount (g : r.Good) (l : i < r.len) (p : r.straight i)
    (h : j≤i) : total (r.bill i) j = -(r.paint i * total (r.signal i) j) := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [total_step,total_step,ih (by omega),g.bill_eq l p h,Int.mul_add]
    omega

theorem Good.measure (g : r.Good) (v : r.Visible) (l : i < r.len) (p : r.straight i) :
    r.level i = r.base i - 2*(r.paint i * total (r.signal i) i) := by
  have f := (g.front (Nat.le_of_lt l))
  have e := f.outer (v.start l)
  have u : i < (r.front i).chart.s.n := Nat.lt_succ_self i
  have s := f.legal.wind e u
  rw [Board.ordinate,f.legal.sum e u,← letters_turn,front_letters] at s
  change r.base i + 2 * total (r.bill i) i = r.base 0 + turn (r.letters 0 i) at s
  rw [g.amount l p (Nat.le_refl _)] at s
  unfold level
  omega

theorem Good.uncharged (g : r.Good) (v : r.Visible) (l : i < r.len)
    (p : r.straight i) (d : ∀ k, k < i → ¬ r.transit i k) : r.level i = r.base i := by
  have z : ∀ j, j ≤ i → total (r.signal i) j = 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro h
      rw [total_step,ih (by omega),signal_off (d _ h),Int.add_zero]
  rw [g.measure v l p,z _ (by omega),Int.mul_zero,Int.mul_zero,Int.sub_zero]

theorem grade_cut (g : r.Good) (l : i < r.len) (p : r.straight i) :
    r.grade = r.level i + (r.retreat 0).level (r.len-(i+1)) := by
  have s := g.split (show i+1 ≤ r.len from l)
  have e : riseOf (r.read i (i+1)) = 0 := by
    unfold straight at p
    rw [read,p]
    cases r.dir (i+1) <;>
      cases (decide (r.wall i false < r.wall (i+1) false) == !r.face i) <;> decide
  have h : (r.retreat 0).letters 0 (r.len-(i+1)) =
      (r.retreat (i+1)).word := by
    change _ = (r.retreat (i+1)).letters 0 (r.len-(i+1))
    rw [g.back (by omega) 0,g.back (by omega) (i+1)]
  rw [grade,s,turn_app,turn_rev,level,level,h]
  unfold word
  rw [front_letters,show (r.front (i+1)).len = i+1 from rfl,letters_split r 0 i 1,turn_app,Nat.zero_add,letters,turn_cons,e,letters]
  have b : (r.retreat 0).base 0 = r.base r.len := rfl
  rw [b,show turn [] = 0 from rfl]
  omega

end Morgan.Bank.Road
