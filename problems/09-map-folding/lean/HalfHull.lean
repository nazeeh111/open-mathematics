import MapFolding

/-! Reflection of integral comparison coordinates about a half-integral point. -/

namespace MapFolding.HalfHull

abbrev Coordinates (n : Nat) := Cell n → Cell n → Int

def cycle (x : Coordinates n) (a b c : Cell n) : Int :=
  x a b + x b c + x c a

def signed (x : Coordinates n) (e f : Crease n) : Int :=
  x e.lower f.lower - x e.upper f.lower - x e.lower f.upper + x e.upper f.upper

/-- Signed constraints are needed for disjoint hinges. Shared endpoints
cannot strictly alternate. Coordinates on the diagonal are set to zero. -/
structure Feasible (mv : Assignment n) (scale : Int) (x : Coordinates n) : Prop where
  diag : ∀ a, x a a = 0
  box : ∀ a b, 0 ≤ x a b ∧ x a b ≤ scale
  reverse : ∀ a b, a ≠ b → x a b + x b a = scale
  triangle : ∀ a b c, a ≠ b → b ≠ c → c ≠ a →
    scale ≤ cycle x a b c ∧ cycle x a b c ≤ 2 * scale
  direction : ∀ e, x (mv.segment e).lower (mv.segment e).upper = scale
  page : ∀ e f,
    (mv.segment e).side = (mv.segment f).side →
    (mv.segment e).lower ≠ (mv.segment f).lower →
    (mv.segment e).lower ≠ (mv.segment f).upper →
    (mv.segment e).upper ≠ (mv.segment f).lower →
    (mv.segment e).upper ≠ (mv.segment f).upper →
    signed x (mv.segment e) (mv.segment f) = 0

/-- The integral point agrees with the mean at every tight box or triangle bound. -/
structure SharesTight (x y : Coordinates n) : Prop where
  box : ∀ a b, (x a b = 0 → y a b = 0) ∧ (x a b = 2 → y a b = 1)
  triangle : ∀ a b c, a ≠ b → b ≠ c → c ≠ a →
    (cycle x a b c = 2 → cycle y a b c = 1) ∧
    (cycle x a b c = 4 → cycle y a b c = 2)

def reflect (x y : Coordinates n) : Coordinates n :=
  fun a b => x a b - y a b

theorem reflection_feasible {mv : Assignment n} {x y : Coordinates n}
    (hx : Feasible mv 2 x) (hy : Feasible mv 1 y) (tight : SharesTight x y) :
    Feasible mv 1 (reflect x y) := by
  constructor
  · intro a
    simp [reflect, hx.diag, hy.diag]
  · intro a b
    have := hx.box a b
    have := hy.box a b
    have := tight.box a b
    unfold reflect
    omega
  · intro a b ne
    have := hx.reverse a b ne
    have := hy.reverse a b ne
    unfold reflect
    omega
  · intro a b c ab bc ca
    have := hx.triangle a b c ab bc ca
    have := hy.triangle a b c ab bc ca
    have := tight.triangle a b c ab bc ca
    simp only [cycle, reflect] at *
    omega
  · intro e
    simp [reflect, hx.direction, hy.direction]
  · intro e f side ll lu ul uu
    have := hx.page e f side ll lu ul uu
    have := hy.page e f side ll lu ul uu
    simp only [signed, reflect] at *
    omega

theorem valid_stack_of_integral {mv : Assignment n} {y : Coordinates n}
    (hy : Feasible mv 1 y) :
    ValidStack mv (fun a b => y a b = 1) := by
  have antisymm : ∀ a b, y a b = 1 → y b a ≠ 1 := by
    intro a b forward reverse
    by_cases same : a = b
    · subst b
      have := hy.diag a
      omega
    · have := hy.reverse a b same
      omega
  have neq (u v : Cell n) (h : y u v = 1) : u ≠ v := by
    intro eq
    subst v
    have := hy.diag u
    omega
  have trans {a b c : Cell n} (ab : y a b = 1) (bc : y b c = 1) : y a c = 1 := by
    have ac : a ≠ c := by
      intro eq
      subst c
      exact antisymm _ _ ab bc
    have := (hy.triangle a b c (neq _ _ ab) (neq _ _ bc) (Ne.symm ac)).2
    have := hy.reverse a c ac
    have := hy.box a c
    unfold cycle at *
    omega
  refine ⟨?_, @trans, ?_, hy.direction, ?_⟩
  · intro c
    simp [hy.diag c]
  · intro a b ne
    have := hy.reverse a b ne
    have := hy.box a b
    have := hy.box b a
    omega
  · intro e f side alt
    let a := (mv.segment e).lower
    let b := (mv.segment e).upper
    let c := (mv.segment f).lower
    let d := (mv.segment f).upper
    change (y a c = 1 ∧ y c b = 1 ∧ y b d = 1) ∨
      (y c a = 1 ∧ y a d = 1 ∧ y d b = 1) at alt
    have ab : y a b = 1 := hy.direction e
    have cd : y c d = 1 := hy.direction f
    rcases alt with ⟨ac, cb, bd⟩ | ⟨ca, ad, db⟩
    · have ad := trans ab bd
      have hpage := hy.page e f side (neq _ _ ac) (neq _ _ ad)
        (Ne.symm (neq _ _ cb)) (neq _ _ bd)
      have hrev := hy.reverse c b (neq _ _ cb)
      change y a c - y b c - y a d + y b d = 0 at hpage
      omega
    · have cb := trans ca ab
      have hpage := hy.page e f side (Ne.symm (neq _ _ ca)) (neq _ _ ad)
        (Ne.symm (neq _ _ cb)) (Ne.symm (neq _ _ db))
      have hr₁ := hy.reverse c a (neq _ _ ca)
      have hr₂ := hy.reverse c b (neq _ _ cb)
      have hr₃ := hy.reverse d b (neq _ _ db)
      change y a c - y b c - y a d + y b d = 0 at hpage
      omega

/-- The 0–1 coordinates of an order. -/
noncomputable def coordinates (below : Cell n → Cell n → Prop) : Coordinates n :=
  fun a b => by
    classical
    exact if below a b then 1 else 0

theorem feasible_of_valid_stack {mv : Assignment n} {below : Cell n → Cell n → Prop}
    (valid : ValidStack mv below) : Feasible mv 1 (coordinates below) := by
  classical
  obtain ⟨irrefl, trans, total, direction, noCross⟩ := valid
  have opposed {a b : Cell n} (ne : a ≠ b) : below b a ↔ ¬ below a b := by
    constructor
    · intro ba ab
      exact irrefl a (trans ab ba)
    · exact (total a b ne).resolve_left
  constructor
  · intro a
    simp [coordinates, irrefl]
  · intro a b
    unfold coordinates
    split <;> omega
  · intro a b ne
    by_cases ab : below a b <;> simp [coordinates, opposed ne, ab]
  · intro a b c ab bc ca
    have nCycle : ¬ (below a b ∧ below b c ∧ below c a) := by
      rintro ⟨hab, hbc, hca⟩
      exact irrefl a (trans (trans hab hbc) hca)
    have nReverse : ¬ (¬ below a b ∧ ¬ below b c ∧ ¬ below c a) := by
      rintro ⟨hab, hbc, hca⟩
      exact irrefl a (trans (trans ((opposed ca).2 hca) ((opposed bc).2 hbc))
        ((opposed ab).2 hab))
    by_cases hab : below a b <;> by_cases hbc : below b c <;> by_cases hca : below c a <;>
      simp_all [cycle, coordinates]
  · intro e
    simp [coordinates, direction e]
  · intro e f side ll lu ul uu
    let a := (mv.segment e).lower
    let b := (mv.segment e).upper
    let c := (mv.segment f).lower
    let d := (mv.segment f).upper
    have interval (p : Cell n) (ne : b ≠ p) :
        coordinates below a p - coordinates below b p =
          if below a p ∧ below p b then 1 else 0 := by
      by_cases ap : below a p
      · simp only [coordinates, if_pos ap, true_and, opposed ne]
        by_cases bp : below b p <;> simp [bp, ap]
      · have bp : ¬ below b p := fun h => ap (trans (direction e) h)
        simp [coordinates, ap, bp]
    have cc := interval c ul
    have dd := interval d uu
    have noAlt := noCross e f side
    change ¬ ((below a c ∧ below c b ∧ below b d) ∨
      (below c a ∧ below a d ∧ below d b)) at noAlt
    have equiv : (below a c ∧ below c b) ↔ (below a d ∧ below d b) := by
      constructor
      · rintro ⟨ac, cb⟩
        have ad : below a d := trans ac (direction f)
        have bd : ¬ below b d := fun h => noAlt (Or.inl ⟨ac, cb, h⟩)
        exact ⟨ad, (opposed uu).2 bd⟩
      · rintro ⟨ad, db⟩
        have cb : below c b := trans (direction f) db
        have ca : ¬ below c a := fun h => noAlt (Or.inr ⟨h, ad, db⟩)
        exact ⟨(opposed (Ne.symm ll)).2 ca, cb⟩
    change coordinates below a c - coordinates below b c - coordinates below a d +
      coordinates below b d = 0
    by_cases inside : below a d ∧ below d b
    · have first := equiv.mpr inside
      simp only [if_pos first, if_pos inside] at cc dd
      omega
    · have first := fun h => inside (equiv.mp h)
      simp only [if_neg first, if_neg inside] at cc dd
      omega

theorem coordinates_recover_order {below : Cell n → Cell n → Prop} (a b : Cell n) :
    coordinates below a b = 1 ↔ below a b := by
  classical
  by_cases h : below a b <;> simp [coordinates, h]

theorem reflection_to_valid_stack {mv : Assignment n} {x y : Coordinates n}
    (hx : Feasible mv 2 x) (hy : Feasible mv 1 y) (tight : SharesTight x y) :
    ValidStack mv (fun a b => x a b - y a b = 1) :=
  valid_stack_of_integral (reflection_feasible hx hy tight)

/-- Integer masses express an exact finite convex combination after clearing
denominators. The entries of each sampled point are integral. -/
def weighted {α : Type} (f : α → Int) : List (Int × α) → Int
  | [] => 0
  | (weight, point) :: rest => weight * f point + weighted f rest

private theorem weighted_add {α : Type} (f g : α → Int) (terms : List (Int × α)) :
    weighted (fun p => f p + g p) terms = weighted f terms + weighted g terms := by
  induction terms with
  | nil => simp [weighted]
  | cons head rest ih =>
    rcases head with ⟨w, p⟩
    simp only [weighted, Int.mul_add, ih]
    omega

private theorem weighted_const {α : Type} (b : Int) (terms : List (Int × α)) :
    weighted (fun _ => b) terms = weighted (fun _ => 1) terms * b := by
  induction terms with
  | nil => simp [weighted]
  | cons head rest ih =>
    rcases head with ⟨w, p⟩
    simp [weighted, ih, Int.add_mul]

private theorem weighted_nonnegative {α : Type} {f : α → Int} {terms : List (Int × α)}
    (h : ∀ p ∈ terms, 0 ≤ p.1 ∧ 0 ≤ f p.2) : 0 ≤ weighted f terms := by
  induction terms with
  | nil => simp [weighted]
  | cons head rest ih =>
    rcases head with ⟨w, p⟩
    have here := h (w, p) (List.mem_cons_self ..)
    change 0 ≤ w ∧ 0 ≤ f p at here
    have := Int.mul_nonneg here.1 here.2
    have := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [weighted]
    omega

private theorem at_lower {α : Type} {f : α → Int} {base weight : Int} {point : α}
    {rest : List (Int × α)}
    (positive : 0 < weight)
    (lower : ∀ p ∈ (weight, point) :: rest, 0 ≤ p.1 ∧ base ≤ f p.2)
    (mean : weighted f ((weight, point) :: rest) =
      weighted (fun _ => 1) ((weight, point) :: rest) * base) :
    f point = base := by
  let gap := fun p => f p - base
  have split := weighted_add gap (fun _ => base) ((weight, point) :: rest)
  have hg : (fun p => gap p + base) = f := by
    funext p
    simp [gap]
  rw [hg, weighted_const, mean] at split
  have remainder : 0 ≤ weighted gap rest :=
    weighted_nonnegative (fun p hp =>
      let h := lower p (List.mem_cons_of_mem _ hp)
      ⟨h.1, by dsimp [gap]; have := h.2; omega⟩)
  have l := (lower (weight, point) (List.mem_cons_self ..)).2
  by_cases eq : f point = base
  · exact eq
  · change base ≤ f point at l
    have diff : 0 < gap point := by dsimp [gap]; omega
    have := Int.mul_pos positive diff
    simp only [weighted] at split
    omega

private theorem at_upper {α : Type} {f : α → Int} {base weight : Int} {point : α}
    {rest : List (Int × α)}
    (positive : 0 < weight)
    (upper : ∀ p ∈ (weight, point) :: rest, 0 ≤ p.1 ∧ f p.2 ≤ base)
    (mean : weighted f ((weight, point) :: rest) =
      weighted (fun _ => 1) ((weight, point) :: rest) * base) :
    f point = base := by
  let gap := fun p => base - f p
  have split := weighted_add gap f ((weight, point) :: rest)
  have hg : (fun p => gap p + f p) = (fun _ => base) := by
    funext p
    simp [gap]
  rw [hg, weighted_const, mean] at split
  have remainder : 0 ≤ weighted gap rest :=
    weighted_nonnegative (fun p hp =>
      let h := upper p (List.mem_cons_of_mem _ hp)
      ⟨h.1, by dsimp [gap]; have := h.2; omega⟩)
  have u := (upper (weight, point) (List.mem_cons_self ..)).2
  by_cases eq : f point = base
  · exact eq
  · change f point ≤ base at u
    have diff : 0 < gap point := by dsimp [gap]; omega
    have := Int.mul_pos positive diff
    simp only [weighted] at split
    omega

/-- The point with positive mass shares every tight box and triangle constraint
of the half-integral mean. List order is arbitrary, so the supported point can
be placed first. -/
theorem support_shares_tight {mv : Assignment n} {x y : Coordinates n}
    {weight : Int} {rest : List (Int × Coordinates n)}
    (positive : 0 < weight)
    (feasible : ∀ p ∈ (weight, y) :: rest, 0 ≤ p.1 ∧ Feasible mv 1 p.2)
    (mean : ∀ a b, weighted (fun z => 2 * z a b) ((weight, y) :: rest) =
      weighted (fun _ => 1) ((weight, y) :: rest) * x a b) :
    SharesTight x y := by
  constructor
  · intro a b
    refine ⟨?_, ?_⟩
    · intro hx
      have eq := at_lower (f := fun z => 2 * z a b) positive
        (fun p hp =>
          let h := feasible p hp
          ⟨h.1, show 0 ≤ 2 * p.2 a b by have := (h.2.box a b).1; omega⟩)
        (by simpa only [hx] using mean a b)
      dsimp at eq
      omega
    · intro hx
      have eq := at_upper (f := fun z => 2 * z a b) positive
        (fun p hp =>
          let h := feasible p hp
          ⟨h.1, show 2 * p.2 a b ≤ 2 by have := (h.2.box a b).2; omega⟩)
        (by simpa only [hx] using mean a b)
      dsimp at eq
      omega
  · intro a b c ab bc ca
    let terms := (weight, y) :: rest
    let mass := weighted (fun _ => 1) terms
    have cycleMean : weighted (fun z => 2 * cycle z a b c) terms =
        mass * cycle x a b c := by
      have h : (fun z => 2 * cycle z a b c) =
          (fun z => (2 * z a b + 2 * z b c) + 2 * z c a) := by
        funext z
        unfold cycle
        omega
      rw [h, weighted_add, weighted_add, mean a b, mean b c, mean c a]
      simp [cycle, mass, terms, Int.mul_add]
    refine ⟨?_, ?_⟩
    · intro hx
      have eq := at_lower (f := fun z => 2 * cycle z a b c) positive
        (fun p hp =>
          let h := feasible p hp
          ⟨h.1, show 2 ≤ 2 * cycle p.2 a b c by
            have := (h.2.triangle a b c ab bc ca).1
            omega⟩)
        (by simpa only [terms, mass, hx] using cycleMean)
      dsimp at eq
      omega
    · intro hx
      have eq := at_upper (f := fun z => 2 * cycle z a b c) positive
        (fun p hp =>
          let h := feasible p hp
          ⟨h.1, show 2 * cycle p.2 a b c ≤ 4 by
            have := (h.2.triangle a b c ab bc ca).2
            omega⟩)
        (by simpa only [terms, mass, hx] using cycleMean)
      dsimp at eq
      omega

/-- A positive-weight integral comparison point in a finite rational mixture
has an integral reflected partner which is a valid stack. -/
theorem support_reflection {mv : Assignment n} {x y : Coordinates n}
    {weight : Int} {rest : List (Int × Coordinates n)}
    (hx : Feasible mv 2 x)
    (positive : 0 < weight)
    (feasible : ∀ p ∈ (weight, y) :: rest, 0 ≤ p.1 ∧ Feasible mv 1 p.2)
    (mean : ∀ a b, weighted (fun z => 2 * z a b) ((weight, y) :: rest) =
      weighted (fun _ => 1) ((weight, y) :: rest) * x a b) :
    ValidStack mv (fun a b => x a b - y a b = 1) :=
  reflection_to_valid_stack hx (feasible _ (List.mem_cons_self ..)).2
    (support_shares_tight positive feasible mean)

/-- Membership in the finite rational hull is equivalent to being the midpoint
of two integral orderings. The orders may coincide. -/
theorem finite_hull_iff_midpoint {mv : Assignment n} {x : Coordinates n}
    (hx : Feasible mv 2 x) :
    (∃ weight : Int, ∃ y : Coordinates n, ∃ rest : List (Int × Coordinates n),
      0 < weight ∧
      (∀ p ∈ (weight, y) :: rest, 0 ≤ p.1 ∧ Feasible mv 1 p.2) ∧
      (∀ a b, weighted (fun z => 2 * z a b) ((weight, y) :: rest) =
        weighted (fun _ => 1) ((weight, y) :: rest) * x a b)) ↔
    (∃ y z : Coordinates n, Feasible mv 1 y ∧ Feasible mv 1 z ∧
      ∀ a b, x a b = y a b + z a b) := by
  constructor
  · rintro ⟨weight, y, rest, positive, feasible, mean⟩
    have hy := (feasible _ (List.mem_cons_self ..)).2
    have tight := support_shares_tight positive feasible mean
    refine ⟨y, reflect x y, hy, reflection_feasible hx hy tight, ?_⟩
    intro a b
    simp [reflect]
    omega
  · rintro ⟨y, z, hy, hz, sum⟩
    refine ⟨1, y, [(1, z)], by decide, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by change 0 ≤ (1 : Int); decide, hy⟩
      · exact ⟨by change 0 ≤ (1 : Int); decide, hz⟩
    · intro a b
      simp [weighted]
      have := sum a b
      omega

end MapFolding.HalfHull
