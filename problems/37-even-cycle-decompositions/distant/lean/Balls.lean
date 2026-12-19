import Std
namespace Quartic.Deep

def depth (l : Nat) := 10 + (l-48)/40

theorem shortcut (l k : Nat) (short : 2*k ≤ l+8) (girth : 48 ≤ k) :
    k+40 ≤ l ∧ depth k+1 ≤ depth l := by
  unfold depth
  omega

theorem twoOmissions (l k : Nat) (dropBound : k+92 ≤ l+4) (girth : 48 ≤ k) :
    k+40 ≤ l ∧ depth k+1 ≤ depth l := by
  unfold depth
  omega

theorem radii (l i : Nat) (hl : l ≥ 480) (small : i < l/96) :
    1+l/96 < depth l ∧
    l/2+4*i+4 + 40*(l/96) ≤ l ∧ 12*i+6 + 40*(l/96) ≤ l ∧
    (∀ k ≥ 48, k+40*(l/96) ≤ l → depth k+l/96 ≤ depth l) := by
  unfold depth
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k hk hw
  omega

theorem parityThree (a b c : Bool) : a=b ∨ b=c ∨ a=c := by decide +revert

-- With ball size a now and b at the next step, 'incident' is
-- multiplied by 94 to use alpha = 48/47 without fractions.
theorem expansion (a b p t : Nat) (small : t ≤ 16)
    (incident : 94*(4*a)+96*p ≤ 94*(p+t)+96*(a+b)) :
    29*a ≤ 10*b+160 := by omega

structure Balls (p r x : Nat) where
  card : Nat → Nat
  start : p ≤ card 0 + 1
  step : ∀ i, i < r → 29*card i ≤ 10*card (i+1)+160
  inside : card r ≤ x

theorem grow {p r x : Nat} (h : Balls p r x) (many : 20 ≤ p)
    (i : Nat) (hi : i ≤ r) : 9+2^i*(p-10) ≤ h.card i := by
  induction i with
  | zero =>
    have := h.start
    rw [Nat.pow_zero, Nat.one_mul]
    omega
  | succ i ih =>
    have g := ih (by omega)
    have f := h.step i hi
    rw [Nat.pow_succ, Nat.mul_comm (2^i) 2, Nat.mul_assoc]
    omega

/-- Either the bound from minimality against a dense smaller set,
tested on powers of two, or the sparse alternative after integrality. -/
def sizeBound (p t x b : Nat) :=
  (2^32 ≤ x ∧ ∀ i : Nat, 2^i ≤ x → 384*i < 2*p+2*t+384) ∨
  (x < 2*b ∧ b ≤ 2*p+2*t)

theorem exclude {l p t x b : Nat} (range : p ≤ 2*l) (small : t ≤ 16)
    (budget : sizeBound p t x b) (long : l ≥ 480) (many : p ≥ 20)
    (h : Balls p (l/96-1) x) : False := by
  let r := l/96-1
  have gr := grow h many r (Nat.le_refl r)
  have endr := h.inside
  have hr : 4 ≤ r := by unfold r; omega
  have g : 9+2^r*(p-10) ≤ x := Nat.le_trans gr endr
  rcases budget with ⟨x32,f⟩ | ⟨a,c⟩
  · have e := f 32 x32
    have hb : 2^12 ≤ p-10 := by omega
    have hx : 2^(r+12) ≤ x := by
      rw [Nat.pow_add]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hb) (by omega)
    have := f (r+12) hx
    unfold r at this
    omega
  · have h16 : 16 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0<2) hr
    have := Nat.mul_le_mul_right (p-10) h16
    omega

theorem sparse {l p t x b : Nat} (range : p ≤ 2*l) (small : t ≤ 16)
    (budget : sizeBound p t x b)
    (growth : l ≥ 480 → p ≥ 20 → Balls p (l/96-1) x) :
    x < 3904 ∧ b ≤ 2*p+2*t := by
  have limited : p ≤ 960 := by
    apply Classical.byContradiction
    intro no
    have a : l ≥ 480 := by omega
    have m : p ≥ 20 := by omega
    exact exclude range small budget a m (growth a m)
  rcases budget with ⟨x32,f⟩ | ⟨a,c⟩
  · have := f 32 x32
    omega
  · omega

/-- A connected piece of X with p edges to C and o edges out of A.
w and y count vertices at the outside boundary and at attachments. -/
structure Piece (l p t x b : Nat) where
  w : Nat
  y : Nat
  o : Nat
  split : b = p+t+o
  outside : o ≤ 2*w
  near : p ≤ y+1
  spread : y ≤ x
  repeatBit : y < p → 48 ≤ l/2+2
  path : 0 < p → 0 < o → w+y+(depth l - 3) ≤ x
  moore : x < 3904 → 5*x < 3*b
  tree : x < 48 → b = 2*x+2

theorem smallCut {l p t x b : Nat} (range : p ≤ 2*l) (small : t ≤ 16)
    (budget : sizeBound p t x b)
    (growth : l ≥ 480 → p ≥ 20 → Balls p (l/96-1) x)
    (h : Piece l p t x b) :
    x ≤ 2*t ∧ (p > 0 → h.o = 0 ∧ x < 48 ∧ x+1 ≤ t) := by
  obtain ⟨lim,cut⟩ := sparse range small budget growth
  have lower := h.moore lim
  have away := h.outside
  have balance := h.split
  have near := h.near
  have rep := h.repeatBit
  have num := h.spread
  have tree := h.tree
  by_cases hit : p > 0
  · have ho : h.o = 0 := by
      apply Classical.byContradiction
      intro ne
      have d := h.path hit (by omega)
      unfold depth at d
      have w : h.w+p+7 ≤ x := by omega
      omega
    omega
  · omega

end Quartic.Deep
