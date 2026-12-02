import Std

namespace APNFour

abbrev K := BitVec 2
abbrev Point := K × K

-- Polynomial basis 1,t with t²=t+1.
def mul (a b : K) : K :=
  (if b.getLsbD 0 then a else 0) ^^^
  (if b.getLsbD 1 then (a <<< 1) ^^^ (if a.getLsbD 1 then 3 else 0) else 0)

def pow (a : K) : Nat → K
  | 0 => 1
  | k+1 => mul a (pow a k)

def trace (a : K) := a ^^^ mul a a
def f (a x : K) := pow x 3 ^^^ mul (pow a 2) (trace (mul (pow a 3) (pow x 9)))

theorem values : ∀ a : K, a ≠ 0 →
    f a 0 = 0 ∧ f a 1 = 1 ∧ f a 2 = 1 ∧ f a 3 = 1 := by decide

def sum3 (p q r : Point) : Point :=
  (p.1 ^^^ q.1 ^^^ r.1, p.2 ^^^ q.2 ^^^ r.2)

theorem fourCases : ∀ x : K, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

theorem fourth (u v w z : K) (h₁ : u ≠ v) (h₂ : u ≠ w) (h₃ : u ≠ z)
    (h₄ : v ≠ w) (h₅ : v ≠ z) (h₆ : w ≠ z) : u ^^^ v ^^^ w = z := by
  rcases fourCases u with rfl|rfl|rfl|rfl <;>
    rcases fourCases v with rfl|rfl|rfl|rfl <;> try contradiction
  all_goals rcases fourCases w with rfl|rfl|rfl|rfl <;> try contradiction
  all_goals rcases fourCases z with rfl|rfl|rfl|rfl <;> first | contradiction | rfl

-- In characteristic two, the sum of three points is an affine combination.
-- T may mix the two coordinates arbitrarily.
theorem noPermutation (a : K) (ha : a ≠ 0) (T : Point → Point)
    (inj : ∀ {p q}, T p = T q → p = q)
    (aff : ∀ p q r, T (sum3 p q r) = sum3 (T p) (T q) (T r))
    (g : K → K) (ginj : ∀ {u v}, g u = g v → u = v)
    (image : ∀ x, (T (x, f a x)).2 = g (T (x, f a x)).1) : False := by
  let P := fun x : K => T (x, f a x)
  have first : ∀ {x y}, (P x).1 = (P y).1 → x = y := by
    intro x y h
    have h' : (P x).2 = (P y).2 := (image x).trans ((congrArg g h).trans (image y).symm)
    exact congrArg Prod.fst (inj (Prod.ext h h' : P x = P y))
  have second : ∀ {x y}, (P x).2 = (P y).2 → x = y := by
    intro x y h
    exact first (ginj ((image x).symm.trans (h.trans (image y))))
  have hsum : sum3 (P 0) (P 1) (P 2) = P 3 := by
    apply Prod.ext
    · apply fourth <;> intro h <;> have := first h <;> contradiction
    · apply fourth <;> intro h <;> have := second h <;> contradiction
  have orig := inj ((aff (0, f a 0) (1, f a 1) (2, f a 2)).trans hsum)
  obtain ⟨h0,h1,h2,h3⟩ := values a ha
  have := congrArg Prod.snd orig
  change f a 0 ^^^ f a 1 ^^^ f a 2 = f a 3 at this
  rw [h0,h1,h2,h3] at this
  contradiction

#print axioms noPermutation
end APNFour
