import Std

/-!
The signed equation for two directed hinges and the exact local convex
decomposition at a common denominator. The result is local to the four
endpoints of the two hinges.
-/

namespace MapFolding.SignedHinges

def belowBit (a b : Nat) : Int := if a < b then 1 else 0

def signed (a b c d : Nat) : Int :=
  belowBit a c - belowBit a d - belowBit b c + belowBit b d

def Alternates (a b c d : Nat) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

private theorem endpoint_indicator {a b c : Nat} (ab : a < b) (bc : b ≠ c) :
    belowBit a c - belowBit b c = (if a < c ∧ c < b then 1 else 0) := by
  by_cases ac : a < c <;> by_cases cb : c < b <;> by_cases bc' : b < c <;>
    simp [belowBit, ac, cb, bc'] <;> omega

/-- The two alternating orders have opposite signed values. Every
nonalternating order has signed value zero. -/
theorem signed_value {a b c d : Nat} (ab : a < b) (cd : c < d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    signed a b c d =
      if a < c ∧ c < b ∧ b < d then 1
      else if c < a ∧ a < d ∧ d < b then -1
      else 0 := by
  have first := endpoint_indicator ab bc
  have second := endpoint_indicator ab bd
  have identity :
      signed a b c d = (if a < c ∧ c < b then 1 else 0) -
        (if a < d ∧ d < b then 1 else 0) := by
    unfold signed
    omega
  have plus : (a < c ∧ c < b ∧ b < d) ↔ (a < c ∧ c < b) ∧ ¬ (a < d ∧ d < b) := by
    omega
  have minus : (c < a ∧ a < d ∧ d < b) ↔ ¬ (a < c ∧ c < b) ∧ (a < d ∧ d < b) := by
    omega
  rw [identity]
  simp only [plus, minus]
  by_cases cInside : a < c ∧ c < b <;> by_cases dInside : a < d ∧ d < b <;>
    simp [cInside, dInside]

theorem signed_zero_iff_noncrossing {a b c d : Nat} (ab : a < b) (cd : c < d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    signed a b c d = 0 ↔ ¬ Alternates a b c d := by
  rw [signed_value ab cd ac ad bc bd]
  unfold Alternates
  by_cases positive : a < c ∧ c < b ∧ b < d <;>
    by_cases negative : c < a ∧ a < d ∧ d < b <;> simp [positive, negative]

structure Marginals where
  ac : Int
  ad : Int
  bc : Int
  bd : Int
  deriving DecidableEq

def ofRanks (a b c d : Nat) : Marginals :=
  ⟨belowBit a c, belowBit a d, belowBit b c, belowBit b d⟩

/-- The four permitted endpoint orders in ordinal ranks. -/
theorem allowed_vertices :
    ofRanks 0 1 2 3 = ⟨1,1,1,1⟩ ∧
    ofRanks 2 3 0 1 = ⟨0,0,0,0⟩ ∧
    ofRanks 0 3 1 2 = ⟨1,1,0,0⟩ ∧
    ofRanks 1 2 0 3 = ⟨0,1,0,1⟩ := by
  decide

/-- Bounds, monotonicity from the two directed edges, and the signed
equation, all scaled by a common denominator. -/
def LocalLP (scale : Int) (x : Marginals) : Prop :=
  0 ≤ x.bc ∧ x.bc ≤ x.ac ∧ x.ac ≤ x.ad ∧
  x.bc ≤ x.bd ∧ x.bd ≤ x.ad ∧ x.ad ≤ scale ∧
  x.ac - x.ad - x.bc + x.bd = 0

/-- The usual four triangle constraints, with both hinge directions
fixed to the common scale. Each comparison lies in the same scaled box. -/
def DirectedTriangles (scale : Int) (p : Marginals) : Prop :=
  (0 ≤ p.ac ∧ p.ac ≤ scale) ∧ (0 ≤ p.ad ∧ p.ad ≤ scale) ∧
  (0 ≤ p.bc ∧ p.bc ≤ scale) ∧ (0 ≤ p.bd ∧ p.bd ≤ scale) ∧
  (0 ≤ scale + p.bc - p.ac ∧ scale + p.bc - p.ac ≤ scale) ∧
  (0 ≤ scale + p.bd - p.ad ∧ scale + p.bd - p.ad ≤ scale) ∧
  (0 ≤ p.ac + scale - p.ad ∧ p.ac + scale - p.ad ≤ scale) ∧
  (0 ≤ p.bc + scale - p.bd ∧ p.bc + scale - p.bd ≤ scale)

theorem local_lp_iff_triangles (scale : Int) (p : Marginals) :
    LocalLP scale p ↔
      DirectedTriangles scale p ∧ p.ac - p.ad - p.bc + p.bd = 0 := by
  unfold LocalLP DirectedTriangles
  omega

structure Masses where
  abcd : Int
  cdab : Int
  acdb : Int
  cabd : Int

def Nonnegative (w : Masses) : Prop :=
  0 ≤ w.abcd ∧ 0 ≤ w.cdab ∧ 0 ≤ w.acdb ∧ 0 ≤ w.cabd

def Masses.total (w : Masses) : Int := w.abcd+w.cdab+w.acdb+w.cabd

def Masses.combine (w : Masses) : Marginals :=
  ⟨w.abcd+w.acdb, w.abcd+w.acdb+w.cabd, w.abcd, w.abcd+w.cabd⟩

/-- At any common denominator, the local inequalities describe
precisely the convex mixtures of the four nonalternating vertices.
The four masses have the same denominator as the input marginals. -/
theorem scaled_local_hull (scale : Int) (x : Marginals) :
    LocalLP scale x ↔
      ∃ w : Masses, Nonnegative w ∧ w.total = scale ∧ w.combine = x := by
  constructor
  · intro lp
    unfold LocalLP at lp
    let w : Masses := ⟨x.bc, scale-x.ad, x.ac-x.bc, x.bd-x.bc⟩
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [Nonnegative, w]
      omega
    · simp only [Masses.total, w]
      omega
    · obtain ⟨a,b,c,d⟩ := x
      have equation : a-b-c+d = 0 := lp.2.2.2.2.2.2
      clear lp
      simp only [w, Masses.combine, Marginals.mk.injEq]
      change c+(a-c) = a ∧ c+(a-c)+(d-c) = b ∧ True ∧ c+(d-c) = d
      exact ⟨by omega, by omega, trivial, by omega⟩
  · rintro ⟨w, positive, sum, rfl⟩
    simp only [Nonnegative] at positive
    simp only [Masses.total] at sum
    simp only [LocalLP, Masses.combine]
    omega

/-- An up-up, down-down, up-up run cannot place its first cell strictly
between its last two cells. The six nonalternation tests are grouped
by the parity of their physical crease boundaries. -/
theorem first_rank_same_side_of_last_hinge
    (t₀ t₁ t₂ t₃ t₄ t₅ t₆ : Nat)
    (distinct : [t₀,t₁,t₂,t₃,t₄,t₅,t₆].Nodup)
    (up₀ : t₀ < t₁ ∧ t₁ < t₂) (down : t₄ < t₃ ∧ t₃ < t₂)
    (up₁ : t₄ < t₅ ∧ t₅ < t₆)
    (evenPage : ¬ Alternates t₀ t₁ t₃ t₂ ∧
      (¬ Alternates t₀ t₁ t₄ t₅) ∧ (¬ Alternates t₃ t₂ t₄ t₅))
    (oddPage : ¬ Alternates t₁ t₂ t₄ t₃ ∧
      (¬ Alternates t₁ t₂ t₅ t₆) ∧ (¬ Alternates t₄ t₃ t₅ t₆)) :
    t₀ < t₅ ↔ t₀ < t₆ := by
  constructor
  · intro earlier
    exact Nat.lt_trans earlier up₁.2
  · intro later
    by_cases earlier : t₀ < t₅
    · exact earlier
    · exfalso
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, and_true] at distinct
      have t₅Below : t₅ < t₀ := by omega
      have t₅Below₃ : t₅ < t₃ := by
        have noCross := evenPage.2.2
        unfold Alternates at noCross
        omega
      have t₆Below₃ : t₆ < t₃ := by
        have noCross := oddPage.2.2
        unfold Alternates at noCross
        omega
      have t₃Below₁ : t₃ < t₁ := by
        have noCross := oddPage.1
        unfold Alternates at noCross
        omega
      exact evenPage.1 (Or.inl ⟨Nat.lt_trans later t₆Below₃,t₃Below₁,up₀.2⟩)

end MapFolding.SignedHinges
