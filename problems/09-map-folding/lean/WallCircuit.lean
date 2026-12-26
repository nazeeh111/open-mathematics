import CircuitRoad

/-! Discrete turning of a closed wall. A running sum of earlier
visits above a moving rank changes only at the moving wall itself. -/
namespace Morgan.Bank.Road
open Arches Sweep

def spin (r : Road) (a : Bool) (i : Nat) : Int :=
  if r.wall i a < r.wall (i+1) a then r.chart.side i else -r.chart.side i
def past (r : Road) (a : Bool) (i k : Nat) : Int :=
  r.chart.side k * bit (r.wall i a) (r.wall k a)
def tally (r : Road) (a : Bool) (i : Nat) : Int := total (r.past a i) i
def startsLow (r : Road) (a : Bool) := ∀ i, i < r.len → r.wall 0 a ≤ r.wall i a

variable {r : Road} {a : Bool} {i j k : Nat}

theorem Circuit.distinct (c : r.Circuit) (l : i ≤ r.len) (h : j < i)
    (n : i < r.len ∨ 0 < j) : r.wall i a ≠ r.wall j a := by
  intro e
  by_cases m : i < r.len
  · have d := (c.unique m (by omega) e).1
    omega
  rw [show i=r.len by omega,c.lastWall] at e
  have d := (c.unique c.pos (by omega) e).1
  omega

theorem Circuit.diff (c : r.Circuit) (l : i < r.len) :
    r.wall (i+1) a ≠ r.wall i a := by
  have := c.even
  exact c.distinct l (by omega) (by omega)

theorem Circuit.flip_sign (c : r.Circuit) (l : i < r.len) :
    r.chart.side (i+1) = -r.chart.side i := by
  have h := c.flip l
  change (if r.dir (i+1) = r.face (i+1) then (1:Int) else -1) =
    -(if r.dir i = r.face i then (1:Int) else -1)
  unfold side at h
  revert h
  cases r.dir i <;> cases r.dir (i+1) <;> cases r.face i <;> cases r.face (i+1) <;> decide

theorem Circuit.earlier (c : r.Circuit) (l : i < r.len)
    (u : k+1<i) (p : k%2=i%2) :
    r.past a i k + r.past a i (k+1) =
    r.past a (i+1) k + r.past a (i+1) (k+1) := by
  have := c.even
  have q := parallel (c.along (a:=a) (b:=a) l (show k<r.len by omega) p.symm (.inl (by omega)))
    (c.distinct (by omega) (by omega) (by omega)) (c.distinct (by omega) (by omega) (by omega))
    (c.distinct (by omega) (by omega) (by omega)) (c.distinct (by omega) (by omega) (by omega))
  unfold past
  rw [c.flip_sign (by omega),Int.neg_mul,Int.neg_mul,← Int.sub_eq_add_neg,← Int.sub_eq_add_neg,
    ← Int.mul_sub,← Int.mul_sub]
  congr 1
  omega

theorem Circuit.move (c : r.Circuit) (h : r.startsLow a) (l : i < r.len) :
    r.tally a (i+1) = r.tally a i + r.past a (i+1) i := by
  unfold tally
  rw [total_step]
  apply congrArg (· + r.past a (i+1) i)
  apply balance
  · intro _
    have e : r.wall 0 a ≤ r.wall (i+1) a := by
      by_cases m : i+1 < r.len
      · exact h _ m
      rw [show i+1=r.len by omega,c.lastWall]
      exact Nat.le_refl _
    simp [past,bit,Nat.not_lt_of_ge e,Nat.not_lt_of_ge (h _ l)]
  exact fun _ u p => (c.earlier l u p).symm

theorem Circuit.wind_sum (c : r.Circuit) (h : r.startsLow a) (l : i ≤ r.len) :
    total (r.spin a) i = total r.chart.side i - 2*r.tally a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [total_step,total_step,ih (by omega),c.move h l,spin,past,bit]
    have := c.diff (a:=a) (i:=i) l
    split <;> split <;> simp only [Int.mul_zero,Int.mul_one] <;> omega

theorem Circuit.total_zero (c : r.Circuit) : total r.chart.side r.len = 0 := by
  suffices ∀ m, m ≤ r.len → m%2=0 → total r.chart.side m = 0 from
    this _ (Nat.le_refl _) c.even
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro h e
    match m with
    | 0 => rfl
    | 1 => contradiction
    | k+2 =>
      rw [total_step,total_step,c.flip_sign (by omega),ih k (by omega) (by omega) (by omega)]
      omega

theorem Circuit.whole (c : r.Circuit) (h : r.startsLow a) :
    total (r.spin a) r.len = 2*r.chart.side 0 := by
  have sum : ∀ i, 0 < i → i ≤ r.len →
      total (r.past a r.len) i = total r.chart.side i - r.chart.side 0 := by
    intro i
    induction i with
    | zero => intros; omega
    | succ i ih =>
      intro _ l
      by_cases z : i=0
      · subst i
        simp [total,past,c.lastWall,bit]
      have t : r.wall 0 a < r.wall i a := Nat.lt_of_le_of_ne (h i l)
        (fun e => z (c.unique c.pos l e).1.symm)
      rw [total_step,total_step,ih (by omega) (by omega),past,bit,c.lastWall,if_pos t,Int.mul_one]
      omega
  rw [c.wind_sum h (Nat.le_refl _),tally,sum r.len c.pos (Nat.le_refl _),c.total_zero]
  omega

end Morgan.Bank.Road
