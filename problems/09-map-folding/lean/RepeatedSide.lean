import ExcursionChoice

/-! A lower value is repeated if it also occurs on the upper side or
occurs on the lower side of a different run. Values are taken modulo
adding the same integer to all straight-step coordinates. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m x y u v : Nat}

def SameDifferences (r : Road) (f g : Nat → Int) : Prop :=
  ∀ i, i<r.len → r.straight i → ∀ j, j<r.len → r.straight j →
    f i - f j = g i - g j

def Repeated (r : Road) (x : Nat) : Prop :=
  ∃ y, y≤r.len ∧ (r.SameDifferences (r.lowerWind x) (r.wind y) ∨
    (¬r.InRun x y ∧ r.SameDifferences (r.lowerWind x) (r.lowerWind y)))

theorem Door.differences (d : r.Door i j x y) (c : r.Core) :
    r.SameDifferences (r.pole x true) (r.pole y false) := by
  intro k l t w u s
  have := d.poles c l t
  have := d.poles c u s
  omega

theorem SameDifferences.symm {f g : Nat → Int} (h : r.SameDifferences f g) :
    r.SameDifferences g f :=
  fun i l p j v t => (h i l p j v t).symm

theorem Door.from_negative (d : r.Door i j x y) (c : r.Core) (a : r.dir i=false)
    (b : ¬r.InRun x y) : r.Repeated x := by
  refine ⟨y,d.foot.bound d.lower,?_⟩
  have h := d.differences c
  have v := d.start.constant d.mark
  have w := d.foot.constant (c.good.child d.upper d.lower d.mark d.next.1.2)
  cases e : r.dir j
  · left
    simpa only [SameDifferences,pole,v,a,w,e,Bool.false_eq_true,if_false,if_true] using h
  right
  refine ⟨b,?_⟩
  simpa [SameDifferences,pole,v,a,w,e] using h

theorem Door.to_positive (d : r.Door i j x y) (c : r.Core) (a : r.dir j=true)
    (b : ¬r.InRun y x) : r.Repeated y := by
  refine ⟨x,d.start.bound d.upper,?_⟩
  have h := (d.differences c).symm
  have v := d.start.constant d.mark
  have w := d.foot.constant (c.good.child d.upper d.lower d.mark d.next.1.2)
  cases e : r.dir i
  · right
    refine ⟨b,?_⟩
    simpa [SameDifferences,pole,v,a,w,e] using h
  left
  simpa [SameDifferences,pole,v,a,w,e] using h

theorem Fan.root_lower (f : r.Fan p) (c : r.Core)
    (h : ∀ i, i<r.len → r.straight i → ¬r.transit i p) :
    r.SameDifferences (r.lowerWind p) (r.lowerWind (p+1)) := by
  have stay (i : Nat) (l : i<r.len) (s : r.straight i) :
      r.lowerWind p i=r.lowerWind (p+1) i := by
    have a := (c.active i l s).2
    simp only [lowerWind,wind,crossing,total_step,signal_off (h _ l s),Int.add_zero,a]
    by_cases z : i=p
    · subst i
      simp [f.positive,weight_eq,Int.mul_add,Int.mul_sub,unit_paint]
      <;> omega
    have w : i<p+1 ↔ i<p := by omega
    simp only [w]
  intro i l s j u t
  rw [stay _ l s,stay _ u t]

#print axioms Fan.root_lower
end Morgan.Bank.Road
