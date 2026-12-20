import Std

namespace Quartic.Budget

-- Q and D in units of one sixteenth, without signed truncation.
structure Part where
  s : Nat
  b : Nat
  l : Nat
  u : Nat
  sigma : Nat
  pos : s > 0
  parity : b % 2 = 0
  unused : u ≤ b
  charge : sigma ≤ b + l
  one : s = 1 → b = 4 ∧ l = 0 ∧ u = 0
  small : 2 ≤ s → s ≤ 3 → 4 ≤ b ∧ 2*s + 2 ≤ b + 2*l
  parallel : s = 2 → b = 4 → 2 ≤ l

def gain (p : Part) := if p.s < 4 then 0 else 6 - p.sigma
def single (p : Part) := if p.s = 1 then 1 else 0
def raw (p : Part) := 8*(p.b+p.l+gain p)+4*single p
def credit (p : Part) := raw p - (32+p.u)
def few (p : Part) := if 2 ≤ p.s ∧ p.s ≤ 3 then p.s else 0

theorem individual (p : Part) :
    32 + p.u + credit p = raw p ∧
    4 ≤ credit p ∧
    (p.s ≥ 2 → credit p ≥ 8) ∧
    (p.s ≥ 3 → credit p ≥ 10) ∧
    (p.s = 3 → credit p ≥ 12) ∧
    (p.s ≥ 4 → 16 ≤ credit p + p.u) ∧
    7*(p.b+p.l) ≤ credit p + 32 ∧
    (p.b ≥ 8 → 24 ≤ credit p) := by
  have hp := p.pos
  have hq := p.parity
  have hu := p.unused
  have hc := p.charge
  have ho := p.one
  have hs := p.small
  have ha := p.parallel
  unfold credit raw gain single
  split <;> split <;> omega

def tot (f : Part → Nat) (xs : List Part) := (xs.map f).sum
structure Group where
  xs : List Part
  order : 4 ≤ tot Part.s xs
  selfpair : ∀ p, xs = [p] → p.b ≤ 6 → p.u = 0
  mixedpair : ∀ p q, xs = [p,q] ∨ xs = [q,p] →
    q.s = 1 → p.b ≤ 6 → p.u ≤ 4

def margin (g : Group) := tot credit g.xs - 16

-- Components of size two and three with no short lifted cycle.
def High (p : Part) := 2 ≤ p.s → p.s ≤ 3 → p.b = 2*p.s+2

private theorem basic (p : Part) :
    4 ≤ credit p ∧ (2 ≤ p.s → 8 ≤ credit p) ∧
    (3 ≤ p.s → 10 ≤ credit p) ∧
    (4 ≤ p.s → 16 ≤ credit p + p.u) ∧
    (8 ≤ p.b → 24 ≤ credit p) ∧
    (High p → (p.s = 2 → 10 ≤ credit p) ∧ (p.s = 3 → 24 ≤ credit p)) := by
  obtain ⟨_,h,i,j,_,k,d,f⟩ := individual p
  refine ⟨h,i,j,k,f,?_⟩
  intro hh
  constructor
  · intro s
    have := hh (by omega) (by omega)
    omega
  · intro s
    have := hh (by omega) (by omega)
    omega

private theorem singleBound (p : Part) :
    4 + few p ≤ credit p ∧
    (2 ≤ p.s → 8 ≤ credit p) ∧
    (High p → 2 ≤ p.s → 8 + few p ≤ credit p) ∧
    (3 ≤ p.s → 10 ≤ credit p) := by
  obtain ⟨a,b,c,_,_,d⟩ := basic p
  refine ⟨?_,b,?_,c⟩
  · unfold few
    split <;> omega
  · intro h
    have u := d h
    unfold few
    split <;> omega

private theorem tail (xs : List Part) : 4*xs.length + tot few xs ≤ tot credit xs := by
  induction xs with
  | nil => simp [tot]
  | cons p xs ih =>
    have h := (singleBound p).1
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

private theorem twoCase (p q : Part)
    (ord : 4 ≤ p.s + q.s)
    (pairs : q.s = 1 → p.b ≤ 6 → p.u ≤ 4) :
    q.s = 1 → 16 ≤ credit p + credit q ∧
    (High p → 16 + few p + few q ≤ credit p + credit q) := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := basic p
  have ht := (individual p).2.2.2.2.1
  have hp := p.parity
  have hq := (singleBound q).1
  intro sq
  have eq : few q = 0 := by simp [few,sq]
  constructor
  · omega
  · intro h
    have u := hc h
    rw [eq]
    unfold few
    split <;> omega

theorem groupBound (g : Group) :
    16 + margin g = tot credit g.xs ∧
    ((∀ p ∈ g.xs, High p) → tot few g.xs ≤ margin g) := by
  have ord := g.order
  unfold margin
  match e : g.xs with
  | [] =>
    rw [e] at ord
    simp [tot] at ord
  | [p] =>
    rw [e] at ord
    have h := g.selfpair p e
    have f := basic p
    have par := p.parity
    simp [tot] at ord ⊢
    have : few p = 0 := by simp [few,show ¬ p.s ≤ 3 by omega]
    omega
  | [p,q] =>
    rw [e] at ord
    simp [tot] at ord ⊢
    have a := twoCase p q ord (g.mixedpair p q (.inl e))
    have b := twoCase q p (by omega) (g.mixedpair q p (.inr e))
    have u := p.pos
    have v := q.pos
    have r := singleBound p
    have s := singleBound q
    constructor
    · omega
    · intro hp hq
      have ax := fun h => (a h).2 hp
      have bx := fun h => (b h).2 hq
      have r' := r.2.2.1 hp
      have s' := s.2.2.1 hq
      omega
  | [p,q,r] =>
    rw [e] at ord
    simp [tot] at ord ⊢
    have f := singleBound p
    have h := singleBound q
    have i := singleBound r
    constructor
    · omega
    · intro hp hq hr
      have p' := f.2.2.1 hp
      have q' := h.2.2.1 hq
      have r' := i.2.2.1 hr
      omega
  | p :: q :: r :: s :: xs =>
    have t := tail (p :: q :: r :: s :: xs)
    simp only [List.length_cons] at t
    omega

end Quartic.Budget
