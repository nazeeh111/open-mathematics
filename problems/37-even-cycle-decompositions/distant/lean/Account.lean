import Part

namespace Quartic.Budget

def sumG (f : Group → Nat) (gs : List Group) := (gs.map f).sum
def sumP (f : Part → Nat) (gs : List Group) := sumG (fun g => tot f g.xs) gs
def cost (p : Part) := p.b+p.l

private theorem partAccount (xs : List Part) :
    32*xs.length + tot Part.u xs + tot credit xs =
    8*(tot cost xs + tot gain xs) + 4*tot single xs := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have e := (individual x).1
    unfold raw at e
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,cost] at ih ⊢
    omega

theorem account (gs : List Group) :
    32*sumG (fun g => g.xs.length) gs + sumP Part.u gs +
      16*gs.length + sumG margin gs =
      8*(sumP cost gs + sumP gain gs) + 4*sumP single gs := by
  induction gs with
  | nil => simp [sumP,sumG]
  | cons g gs ih =>
    have e := partAccount g.xs
    have h := (groupBound g).1
    simp only [sumP,sumG,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem highSum (gs : List Group) (hg : ∀ g ∈ gs, ∀ p ∈ g.xs, High p) :
    sumP few gs ≤ sumG margin gs := by
  induction gs with
  | nil => simp [sumP,sumG]
  | cons g gs ih =>
    have e := (groupBound g).2 (hg g (.head _))
    have h := ih fun k hk => hg k (.tail _ hk)
    simp only [sumP,sumG,List.map_cons,List.sum_cons] at h ⊢
    omega

/-- Lower bounds for one centre with c clean and d other comparisons.
Probabilities in units of 1/22400. -/
theorem pay (c d w : Nat) (ends : c+d ≤ 4)
    (four : c=4 → 5760 ≤ w)
    (hit : c+d > 0 → 4480 ≤ w) :
    1428*c + 175*d ≤ w := by omega

-- At one singleton, u is the number of available unpaired-end allowances,
-- and j is the number of nonoriginal incidences.
theorem receive (c d u j : Nat) (clean : j=0 → c+u ≥ 4)
    (one : j=1 → d+u ≥ 2) :
    8*c+d+8*u+30*j ≥ 32 := by omega

structure Data where
  gs : List Group
  delta : Nat
  gamma : Nat
  t : Nat
  x : Nat
  loss : Nat
  hit : Nat
  extra : Nat
  -- The pre-experiment estimate multiplied by two, with t = tau.
  dimension : 2*delta+2*gamma+2*loss+2*t+x+sumP cost gs+4 ≤
    2*gs.length+4*sumG (fun g => g.xs.length) gs
  expectation : 1428*hit + 175*extra ≤ 22400*(t+gamma)
  incidence : 32*sumP single gs ≤ 8*hit+extra+8*sumP Part.u gs+60*x

-- Omitting the nonnegative closed-trail excess only weakens the bound.
theorem estimate (a : Data) :
    800*a.delta+50*sumG margin a.gs+800*a.loss+a.hit+25*a.x+1600 ≤
    400*sumP gain a.gs := by
  have h := account a.gs
  have t := a.dimension
  have i := a.incidence
  have e := a.expectation
  omega

theorem near (a : Data) (pos : 1 ≤ a.delta) (bound : sumP gain a.gs ≤ 7) :
    a.delta=1 ∧ a.loss=0 ∧ a.x≤16 ∧ a.hit≤400 ∧
    sumG margin a.gs ≤ 8 ∧ 6 ≤ sumP gain a.gs := by
  have := estimate a
  omega

theorem counted (a : Data) (pos : 1 ≤ a.delta) (bound : sumP gain a.gs ≤ 7)
    (high : ∀ g ∈ a.gs, ∀ p ∈ g.xs, High p) :
    sumP few a.gs ≤ 8 := by
  exact Nat.le_trans (highSum _ high) (near a pos bound).2.2.2.2.1

private theorem atMost {X : Type} {f : X → Nat} {x : X} {xs : List X}
    (mem : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with h|h
    · rw [h]; omega
    · have := ih h; omega

theorem eachCost (a : Data) (pos : 1 ≤ a.delta) (bound : sumP gain a.gs ≤ 7)
    {g : Group} (inG : g ∈ a.gs) {p : Part} (inP : p ∈ g.xs) :
    p.b+p.l ≤ 8 ∧ p.b+2*p.l ≤ 16 := by
  have h : margin g ≤ sumG margin a.gs := atMost inG
  have i : credit p ≤ tot credit g.xs := atMost inP
  have j := (near a pos bound).2.2.2.2.1
  have k := (individual p).2.2.2.2.2.2.1
  have l := (groupBound g).1
  omega

end Quartic.Budget
