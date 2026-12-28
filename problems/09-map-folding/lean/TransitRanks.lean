import PeakReduction

/-! The only earlier hinges contributing to the level of a disjoint
step are hinges connecting its two interiors, in either order. -/
namespace Morgan.Bank.Road
open Comb Sweep Arches

def Below (r : Road) (i j : Nat) := r.hi i < r.lo j

def straight (r : Road) (i : Nat) := r.dir i = r.dir (i+1)

def spans (r : Road) (i k : Nat) :=
  (r.contains i k ∧ r.contains (i+1) (k+1)) ∨
  (r.contains i (k+1) ∧ r.contains (i+1) k)

def transit (r : Road) (i k : Nat) :=
  i%2=k%2 ∧ r.spans i k

def orientWall (r : Road) (i : Nat) : Int := if r.face i then 1 else -1
def weight (r : Road) (i : Nat) : Int :=
  if r.wall i false < r.wall (i+1) false then r.chart.side i else -r.chart.side i

variable {r : Road} {i j k : Nat}

theorem all_below :
    r.Below i j ↔ r.wall i false < r.wall j false ∧ r.wall i false < r.wall j true ∧
      r.wall i true < r.wall j false ∧ r.wall i true < r.wall j true := by
  unfold Below hi lo
  rw [Nat.max_def,Nat.min_def]
  (repeat' split) <;> omega

theorem Good.separated (g : r.Good) (l : i < r.len) :
    r.straight i ↔ r.Below i (i+1) ∨ r.Below (i+1) i := by
  have h := Nat.le_of_lt l
  have m : i+1 ≤ r.len := l
  have u := g.seam h m (by omega)
  have t := g.along (a:=false) (b:=true) l l rfl (.inr (by decide))
  have e := g.flip l
  have a := g.ne (a:=false) (b:=false) h m (.inl (by omega))
  have b := g.ne (a:=false) (b:=true) h m (.inl (by omega))
  have c := g.ne (a:=true) (b:=false) h m (.inl (by omega))
  have d := g.ne (a:=true) (b:=true) h m (.inl (by omega))
  have y := g.ne (a:=false) (b:=true) h h (.inr (by decide))
  have z := g.ne (a:=false) (b:=true) m m (.inr (by decide))
  unfold Apart inside at t u
  rw [all_below,all_below]
  unfold straight
  unfold side face at e
  by_cases f : r.wall i true < r.wall i false <;>
    by_cases w : r.wall (i+1) true < r.wall (i+1) false <;>
    cases x : r.dir i <;> cases v : r.dir (i+1) <;> simp [x,v,f,w] at e <;>
    simp only [Bool.true_eq_false,Bool.false_eq_true,eq_self_iff_true,true_iff,false_iff] <;> omega

theorem Good.probe (g : r.Good) (l : i ≤ r.len) (u : j ≤ r.len) (e : i≠j) :
    (r.contains i j ∧ r.chart.probe i j = -r.orientWall i) ∨
    (¬ r.contains i j ∧ r.chart.probe i j = 0) := by
  by_cases t : r.contains i j
  · left; refine ⟨t,?_⟩
    have d := g.ne (a:=false) (b:=true) l l (.inr (by decide))
    unfold contains lo hi at t
    simp only [Board.probe,chart,bit,orientWall,face]
    by_cases p : r.wall i true < r.wall i false
    · rw [if_neg (by omega),if_pos (by omega),if_pos (decide_eq_true p)]
      rfl
    rw [if_pos (by omega),if_neg (by omega),if_neg (by simp [p])]
    rfl
  exact .inr ⟨t,g.quiet l u e t⟩

theorem no_both (h : r.Below i j ∨ r.Below j i) (l : r.lo k < r.hi k)
    (a : r.contains i k) : ¬r.contains j k := by
  unfold Below at h
  unfold contains at a ⊢
  omega

theorem Good.face_change (g : r.Good) (l : i < r.len) (p : r.straight i) :
    r.orientWall (i+1) = -r.orientWall i := by
  have e := g.flip l
  unfold straight at p
  unfold side at e
  rw [p] at e
  unfold orientWall
  revert e
  cases r.face i <;> cases r.face (i+1) <;> cases r.dir (i+1) <;> decide

theorem Good.offset (g : r.Good) (l : i < r.len) (u : k+1 < i)
    (p : r.straight i) (e : k%2=i%2) :
    r.chart.probe i k - r.chart.probe i (k+1) =
      r.chart.probe (i+1) k - r.chart.probe (i+1) (k+1) ∧
    (r.chart.probe i k ≠ r.chart.probe i (k+1) ↔ r.spans i k) := by
  have v := g.legal.across i k u (show i+1 < r.len+1 by omega) e
  have w := g.face_change l p
  have s := (g.separated l).mp p
  have t := no_both s (g.order (i:=k) (by omega))
  have x := no_both s (g.order (i:=k+1) (by omega))
  have a := g.probe (i:=i) (j:=k) (by omega) (by omega) (by omega)
  have b := g.probe (i:=i) (j:=k+1) (by omega) (by omega) (by omega)
  have c := g.probe (i:=i+1) (j:=k) (by omega) (by omega) (by omega)
  have d := g.probe (i:=i+1) (j:=k+1) (by omega) (by omega) (by omega)
  have z : r.orientWall i ≠ 0 := by unfold orientWall; split <;> decide
  constructor
  · omega
  unfold spans
  rcases a with ⟨ma,ha⟩|⟨ma,ha⟩ <;> rcases b with ⟨mb,hb⟩|⟨mb,hb⟩ <;>
    rcases c with ⟨mc,hc⟩|⟨mc,hc⟩ <;> rcases d with ⟨md,hd⟩|⟨md,hd⟩ <;>
    first | exact (t ma mc).elim | exact (x mb md).elim | (simp [ma,mb,mc,md]; omega)

end Morgan.Bank.Road
