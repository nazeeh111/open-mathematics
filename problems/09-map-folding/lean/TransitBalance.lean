import TransitReverse

/-! Charge conservation on the transit forest. All the charges on
proper descendants of a positive marker sum to the opposite
charge. For a negative marker they sum to zero. -/
namespace Morgan.Bank.Road
open Sweep DiskWords

variable {r : Road} {i k : Nat}

theorem no_self (r : Road) (i : Nat) : ¬r.transit i i := by
  intro h
  rcases h.2 with ⟨a,_⟩|⟨a,b⟩
  · exact Nat.lt_irrefl _ a.1
  exact Nat.lt_asymm a.1 b.1

theorem Good.balance_rev (g : r.Good) (l : i < r.len) (h : k ≤ r.len) :
    total (r.signal i) k + total (r.rev.signal (r.bar i)) (r.len-k) =
    total (r.signal i) r.len := by
  have step : ∀ m, m ≤ r.len → total (r.signal i) (r.len-m) +
      total (r.rev.signal (r.bar i)) m = total (r.signal i) r.len := by
    intro m
    induction m with
    | zero => intro _; simp [total]
    | succ m ih =>
      intro b
      have e := ih (by omega)
      rw [show r.len-m=r.len-(m+1)+1 by omega,total_step] at e
      have s := g.signal_back (k:=r.len-(m+1)) l (by omega)
      rw [show r.bar (r.len-(m+1)) = m by unfold bar; omega] at s
      rw [total_step _ m,s]
      omega
  simpa [Nat.sub_sub_self h] using step (r.len-k) (by omega)

theorem Good.parts (g : r.Good) (l : i < r.len) :
    total (r.signal i) i + total (r.rev.signal (r.bar i)) (r.bar i) =
      total (r.signal i) r.len := by
  have b := g.balance_rev l (k:=i+1) l
  rw [total_step,signal_off (no_self r i),Int.add_zero] at b
  exact b

def Active (r : Road) : Prop :=
  ∀ i, i < r.len → r.straight i →
    r.level i = r.base i - 2*(r.paint i * total (r.signal i) i) ∧
    total (r.signal i) r.len = (if r.dir i then -r.weight i else 0)

theorem weight_eq (r : Road) (i : Nat) :
    r.weight i = if r.dir i then r.paint i else -r.paint i := by
  unfold weight paint orientWall
  change (if _ then (if r.dir i = r.face i then (1:Int) else -1)
    else -(if r.dir i = r.face i then (1:Int) else -1)) = _
  cases r.dir i <;> cases r.face i <;> split <;> rfl

theorem Good.active (g : r.Good) (v : r.Visible) (h : r.grade=2) : r.Active := by
  intro i l p
  have a := g.measure v l p
  refine ⟨a,?_⟩
  have b := g.rev.measure v.rev (bar_bound l) (straight_back l p)
  rw [g.paint_back l p,back_base l p] at b
  have f := grade_cut g l p
  change r.grade = r.level i + r.rev.level (r.bar i) at f
  have t := g.parts l
  have z : r.paint i = 1 ∨ r.paint i = -1 := by
    unfold paint orientWall
    split <;> split <;> decide
  rw [weight_eq]
  unfold base at a b
  rcases z with z|z <;> cases w : r.dir i <;>
    simp only [z,w,if_true,if_false,Bool.false_eq_true,Int.one_mul,Int.neg_mul] at a b ⊢ <;>
    omega

theorem Active.no_descendants (e : r.Active) (l : i < r.len) (p : r.straight i)
    (d : ∀ k, k < r.len → ¬ r.transit i k) : r.dir i=false ∧ r.level i=1 := by
  obtain ⟨a,b⟩ := e i l p
  have z : ∀ j, j ≤ r.len → total (r.signal i) j = 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro h
      rw [total_step,ih (by omega),signal_off (d _ h),Int.add_zero]
  have s : r.weight i ≠ 0 := by
    unfold weight Board.side
    split <;> split <;> decide
  have t : r.dir i = false := by
    cases h : r.dir i
    · rfl
    rw [z _ (Nat.le_refl _),if_pos h] at b
    omega
  exact ⟨t,by simp [a,base,t,z _ (Nat.le_of_lt l)]⟩

end Morgan.Bank.Road
