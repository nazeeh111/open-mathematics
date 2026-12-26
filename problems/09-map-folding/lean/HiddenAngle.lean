import RankDefect

/-! The height correction at any straight mark is the signed
number of visits that enclose the starting column. -/
namespace Morgan.Bank.Road
open Sweep DiskWords

def around (r : Road) (a i : Nat) :=
  if r.lo i < r.lo a ∧ r.hi a < r.hi i then (if r.dir i then (1:Int) else -1) else 0

def shadow (r : Road) (i : Nat) := total (r.around 0) (i+1)

variable {r : Road} {i a : Nat}

theorem off_shadow (f : ¬r.contains i a) : r.around a i = 0 := if_neg f
theorem on_shadow (f : r.contains i a) :
    r.around a i = if r.dir i then (1:Int) else -1 := if_pos f

theorem Good.term (g : r.Good) (l : i ≤ r.len) (u : a ≤ r.len) (e : i≠a) :
    r.chart.side i * r.chart.probe i a = -r.around a i := by
  rcases g.probe l u e with ⟨m,h⟩|⟨m,h⟩
  · rw [h,on_shadow m]
    change (if r.dir i = r.face i then (1:Int) else -1) * -r.orientWall i = _
    unfold orientWall
    cases r.dir i <;> cases r.face i <;> decide
  rw [h,off_shadow m,Int.mul_zero,Int.neg_zero]

theorem Good.corrected (g : r.Good) (l : i ≤ r.len) :
    r.level i = r.base i + 2*(total (r.bill i) i + r.shadow i) := by
  induction i with
  | zero =>
    have h : ¬r.contains 0 0 := fun z => Nat.lt_irrefl _ z.1
    simp [level,shadow,off_shadow h,total,letters,turn]
  | succ i ih =>
    have t : i+1<r.chart.s.n := Nat.lt_succ_of_le l
    have h := g.legal.localTurn i t
    change r.base (i+1) + 2*r.chart.charges (i+1) i =
      r.base i + riseOf (r.read i (i+1)) at h
    have k := g.legal.move_stripped t
    rw [g.term l (Nat.zero_le _) (by omega)] at k
    have z := ih (by omega)
    rw [level_step]
    have f : r.shadow (i+1)=r.shadow i + r.around 0 (i+1) := total_step _ _
    change total (r.bill (i+1)) (i+1) =
      total (r.bill i) i + r.chart.charges (i+1) i + -r.around 0 (i+1) at k
    omega

theorem Good.measured (g : r.Good) (l : i < r.len) (p : r.straight i) :
    r.level i = r.base i - 2*(r.paint i * total (r.signal i) i) + 2*r.shadow i := by
  rw [g.corrected (Nat.le_of_lt l),g.amount l p (Nat.le_refl _)]
  omega

def Exposed (r : Road) := ∀ i, i<r.len → r.straight i → r.shadow i = 0

theorem Good.shadow_free (g : r.Good) (a : r.Active) : r.Exposed := by
  intro i l p
  have := (a i l p).1
  have := g.measured l p
  omega

theorem Good.exposed_active (g : r.Good) (l : r.Exposed) (u : r.rev.Exposed)
    (h : r.grade=2) : r.Active := by
  intro i m p
  have a := g.measured m p
  rw [l _ m p,Int.mul_zero,Int.add_zero] at a
  refine ⟨a,?_⟩
  have b := g.rev.measured (bar_bound m) (straight_back m p)
  rw [u _ (bar_bound m) (straight_back m p),Int.mul_zero,Int.add_zero,
    g.paint_back m p,back_base m p] at b
  have f := grade_cut g m p
  change r.grade = r.level i + r.rev.level (r.bar i) at f
  have t := g.parts m
  have z : r.paint i = 1 ∨ r.paint i = -1 := by
    unfold paint orientWall
    split <;> split <;> decide
  rw [weight_eq]
  unfold base at a b
  rcases z with z|z <;> cases w : r.dir i <;>
    simp only [z,w,if_true,if_false,Bool.false_eq_true,Int.one_mul,Int.neg_mul] at a b ⊢ <;>
    omega

#print axioms Good.measured
end Morgan.Bank.Road
