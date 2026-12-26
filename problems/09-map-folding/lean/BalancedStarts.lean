import ActiveSplit

/-! A criterion for all pulse equations in terms of the two
exposed ends. A suffix of turns may shift the reference height
at the right end. -/
namespace Morgan.Bank.Road
open Sweep

def Aligned (r : Road) (c : Int) :=
  ∀ i, i<r.len → r.straight i → 2*r.shadow i=c

variable {r : Road} {i j k : Nat}

theorem Good.both_heights (g : r.Good) (l : i < r.len) (p : r.straight i) :
    r.grade = 2*r.base i - 2*(r.paint i * total (r.signal i) r.len) +
      2*r.shadow i + 2*r.rev.shadow (r.bar i) := by
  have e := grade_cut g l p
  change r.grade = r.level i + r.rev.level (r.bar i) at e
  rw [g.measured l p,g.rev.measured (bar_bound l) (straight_back l p),
    g.paint_back l p,back_base l p] at e
  rw [← g.parts l,Int.mul_add]
  omega

theorem weight_balance (r : Road) (i : Nat) :
    2*r.base i - 2*(r.paint i * total (r.signal i) r.len) = 2 ↔
    total (r.signal i) r.len = (if r.dir i then -r.weight i else 0) := by
  have e : r.paint i = 1 ∨ r.paint i = -1 := by
    unfold paint orientWall
    split <;> split <;> decide
  rw [weight_eq]
  rcases e with e|e <;> cases u : r.dir i <;>
    simp [base,e,u] <;> omega

theorem all_bars {f : Nat → Prop} (w : ∀ i, i<r.len → r.straight i → f (r.bar i)) :
    ∀ j, j<r.rev.len → r.rev.straight j → f j := by
  intro j l p
  rw [len_rev] at l
  have e : r.bar (r.bar j)=j := by unfold bar; omega
  have s : r.straight (r.bar j) := by
    change r.dir (r.len-j)=r.dir (r.len-(j+1)) at p
    rw [straight,show r.bar j+1=r.len-j by unfold bar; omega]
    exact p.symm
  rw [← e]
  exact w _ (by unfold bar;omega) s

theorem Good.start_test (g : r.Good) :
    r.Active ↔ r.Aligned 0 ∧ r.rev.Aligned (r.grade-2) := by
  constructor
  · intro a
    have x := g.shadow_free a
    refine ⟨fun i l p => by rw [x i l p,Int.mul_zero],?_⟩
    apply all_bars
    intro i l p
    have w := g.both_heights l p
    have := (weight_balance r i).mpr (a i l p).2
    rw [x i l p] at w
    omega
  rintro ⟨x,y⟩ i l p
  have a := x i l p
  have b := y _ (bar_bound l) (straight_back l p)
  have t := g.both_heights l p
  exact ⟨by rw [g.measured l p,a,Int.add_zero],(weight_balance r i).mp (by omega)⟩

end Morgan.Bank.Road
