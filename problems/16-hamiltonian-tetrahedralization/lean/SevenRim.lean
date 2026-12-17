import Lean

/-!
The obstruction in the seven-sided disk.  The graph is arbitrary.
The only color count is the sum along an enumeration of all vertices.
The proof uses the neighborhoods of three white vertices.
-/

namespace SevenRim

def sign (c : Bool) : Int := if c then 1 else -1

def tally (c : Nat → Bool) : Nat → Int
  | 0 => sign (c 0)
  | n+1 => tally c n + sign (c (n+1))

theorem twice (c : Nat → Bool) (n : Nat) (h : ∀ i, i < n → c i ≠ c (i+1)) :
    2 * tally c n = sign (c 0) + sign (c n) := by
  induction n with
  | zero => simp [tally]; omega
  | succ n ih =>
    have e := ih (fun i hi => h i (by omega))
    have s : sign (c n) + sign (c (n+1)) = 0 := by
      have d := h n (by omega)
      cases a : c n <;> cases b : c (n+1) <;> simp_all [sign]
    rw [tally]
    omega

theorem ends (c : Nat → Bool) (n : Nat) (h : ∀ i, i < n → c i ≠ c (i+1))
    (one : tally c n = 1) : c 0 = true ∧ c n = true := by
  have e := twice c n h
  rw [one] at e
  cases a : c 0 <;> cases b : c n <;> simp_all [sign]

/-- A spanning order is indexed from zero through n inclusive, and
rank is its inverse. Only the values through n are used. -/
structure Order {α : Type} (g : α → α → Prop) where
  n : Nat
  walk : Nat → α
  rank : α → Nat
  inside : ∀ x, rank x ≤ n
  hit : ∀ x, walk (rank x) = x
  back : ∀ i, i ≤ n → rank (walk i) = i
  forward : ∀ i, i < n → g (walk i) (walk (i+1))
  reverse : ∀ i, i < n → g (walk (i+1)) (walk i)

variable {α : Type} {g : α → α → Prop}

theorem neighbors (p : Order g) (c : α → Bool)
    (h : ∀ i, i < p.n → c (p.walk i) ≠ c (p.walk (i+1)))
    (one : tally (fun i => c (p.walk i)) p.n = 1) (x : α) (w : c x = false) :
    ∃ y z, g x y ∧ g x z ∧ p.rank y + 1 = p.rank x ∧ p.rank x + 1 = p.rank z := by
  obtain ⟨u,v⟩ := ends (fun i => c (p.walk i)) p.n h one
  change c (p.walk 0) = true at u
  change c (p.walk p.n) = true at v
  have t := p.hit x
  have lo : 0 < p.rank x := by
    apply Classical.byContradiction
    intro e
    have r : p.rank x = 0 := by omega
    rw [r] at t
    simp [t,w] at u
  have hi : p.rank x < p.n := by
    have b := p.inside x
    apply Classical.byContradiction
    intro e
    have r : p.rank x = p.n := by omega
    rw [r] at t
    simp [t,w] at v
  refine ⟨p.walk (p.rank x-1),p.walk (p.rank x+1),?_,?_,?_,?_⟩
  · have e := p.reverse (p.rank x-1) (by omega)
    rw [Nat.sub_add_cancel lo,t] at e
    exact e
  · have e := p.forward (p.rank x) hi
    simpa only [t] using e
  · rw [p.back _ (by omega)]
    omega
  · rw [p.back _ (by omega)]

def straddles (x a b : Nat) : Prop :=
  (a+1=x ∧ x+1=b) ∨ (b+1=x ∧ x+1=a)

theorem forced (p : Order g) (x a b : α)
    (h : ∃ y z, g x y ∧ g x z ∧ p.rank y + 1 = p.rank x ∧ p.rank x + 1 = p.rank z)
    (two : ∀ j, g x j → j=a ∨ j=b) :
    straddles (p.rank x) (p.rank a) (p.rank b) := by
  obtain ⟨y,z,hy,hz,l,r⟩ := h
  unfold straddles
  rcases two _ hy with rfl|rfl <;> rcases two _ hz with rfl|rfl <;> omega

theorem outside (u v w a b d : Nat)
    (qu : straddles u a b) (qv : straddles v b d)
    (e : u ≠ v) (f : u ≠ w) (j : v ≠ w) :
    ¬ ((a+1=w ∨ b+1=w ∨ d+1=w) ∧ (w+1=a ∨ w+1=b ∨ w+1=d)) := by
  unfold straddles at *
  omega

theorem exclusion (c : α → Bool) (u v w a b d : α)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (cu : c u = false) (cv : c v = false) (cw : c w = false)
    (nu : ∀ x, g u x → x=a ∨ x=b)
    (nv : ∀ x, g v x → x=b ∨ x=d)
    (nw : ∀ x, g w x → x=a ∨ x=b ∨ x=d)
    (color : ∀ i j, g i j → c i ≠ c j)
    (p : Order g) (one : tally (fun i => c (p.walk i)) p.n = 1) : False := by
  have h : ∀ i, i < p.n → c (p.walk i) ≠ c (p.walk (i+1)) :=
    fun i e => color _ _ (p.forward i e)
  have r := forced p u a b (neighbors p c h one u cu) nu
  have s := forced p v b d (neighbors p c h one v cv) nv
  obtain ⟨y,z,hy,hz,l,t⟩ := neighbors p c h one w cw
  have neq : ∀ i j, i ≠ j → p.rank i ≠ p.rank j := by
    intro i j hij q
    exact hij ((p.hit i).symm.trans ((congrArg p.walk q).trans (p.hit j)))
  apply outside _ _ _ _ _ _ r s (neq _ _ uv) (neq _ _ uw) (neq _ _ vw)
  constructor
  · rcases nw _ hy with rfl|rfl|rfl <;> omega
  · rcases nw _ hz with rfl|rfl|rfl <;> omega

#print axioms twice
#print axioms ends
#print axioms neighbors
#print axioms forced
#print axioms outside
#print axioms exclusion
end SevenRim
