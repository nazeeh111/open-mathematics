import Std

namespace Boundary.Signed

/-- A single-visit closure creates a linear equation in each list.
    a and b are the values after adding the two forms to the prescribed
    extension, evaluated on the singleton line. q is the support parity
    on the part in the large group. -/
theorem different : ∀ a b q m n : Bool,
    ((a ^^ q) = (true ^^ q ^^ m ^^ n)) →
    ((b ^^ q) = (true ^^ q ^^ m ^^ n)) →
    (a = false ∨ b = false) → m ≠ n := by decide

structure Outside where
  light : Nat
  heavy : Nat
  transfers : Nat
  fromLight : transfers ≤ light
  fromHeavy : transfers ≤ heavy

def extra (v : Outside) := min v.light v.heavy
def degree (v : Outside) := v.light + v.heavy

theorem opposite (vs : List Outside) :
    (vs.map Outside.transfers).sum ≤ (vs.map extra).sum ∧
    2*(vs.map extra).sum ≤ (vs.map degree).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have := v.fromLight
    have := v.fromHeavy
    simp only [List.map_cons,List.sum_cons,extra,degree] at ih ⊢
    omega

/-- When the internal discrepancies are zero after switching, the
    smallest allowed weight covers the actual loss on this component. -/
theorem connected (vs : List Outside) (d a l w : Nat)
    (boundary : (vs.map degree).sum = 2*d+2*a)
    (traffic : 2*a ≤ l+(vs.map Outside.transfers).sum)
    (allowance : 6+(vs.map extra).sum ≤ (vs.map degree).sum + w) :
    6 ≤ 2*d+l+w := by
  have := opposite vs
  omega

theorem smallCut (vs : List Outside)
    (positive : (vs.map degree).sum < 6+(vs.map extra).sum)
    (even : ∃ d, (vs.map degree).sum = 2*d) : (vs.map degree).sum ≤ 10 := by
  obtain ⟨d,hd⟩ := even
  have := opposite vs
  omega

theorem disconnected (d a l n m : Nat)
    (cuts : 2*n+3*m ≤ d+a) (visits : a ≤ l)
    (many : 2 ≤ n+m) (size : d ≤ 1 → m=0 → 5 ≤ n)
    (loss : 2*d+l < 6) :
    d=0 ∧ l=5 ∧ a=5 ∧ n=1 ∧ m=1 := by omega

theorem sharedBoundary (internal single : Nat)
    (used : internal ≤ 4) (total : internal+single = 5) : 1 ≤ single := by omega

theorem tight (count dim defects : Nat)
    (spanning : dim ≤ count) (codim : dim = defects)
    (charge : count ≤ defects) : dim = count := by omega

theorem deletion (family rank nonfull left leftRank : Nat)
    (size : left+nonfull = family)
    (basis : leftRank+nonfull ≤ rank)
    (strict : 0 < nonfull → left + rank < family + leftRank) :
    nonfull = 0 := by omega

/-- Additive comparison on a disjoint family after choosing a map on
    its sets. Members can be given a nonzero charge in the lifted
    family even if the bound on their contribution was zero. -/
structure Side where
  old : Nat
  new : Nat
  transfer : old ≤ new

theorem sumWeight (zs : List Side) :
    (zs.map Side.old).sum ≤ (zs.map Side.new).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have := z.transfer
    simp only [List.map_cons,List.sum_cons]
    omega

theorem smallTree (s cut components : Nat) (minimum : 4 ≤ s)
    (small : cut ≤ 10) (somePart : 1 ≤ components)
    (trim : s+components ≤ cut)
    (acyclic : s < 24 → cut = 2*s+2) : s=4 ∧ cut=10 := by omega

theorem zeroWeight (s cut j w : Nat) (tree : s=4 ∧ cut=10)
    (distinct : j=0) (enhanced : w = 6+j-cut) : w=0 := by omega

theorem noSmallDeletion (k comps edges : Nat) (separator : k ≤ 2)
    (multiple : 2 ≤ comps) (connectivity : 4*comps ≤ edges)
    (degree : edges ≤ 4*k) :
    k = 2 ∧ comps=2 ∧ edges=8 := by omega

theorem atMostOne (p q s : Nat) (pBig : s < 2*p) (qBig : s < 2*q)
    (disjoint : p+q ≤ s) : False := by omega

end Boundary.Signed
