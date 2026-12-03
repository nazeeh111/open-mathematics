import Std

namespace Adam.EndpointOrbits

variable {P : Type}

private theorem constantWeight (K : P → Nat) (F : P → Int)
    (c : Nat) (orbit : List P) (hc : ∀ z ∈ orbit, K z = c) :
    (orbit.map (fun z => (K z : Int) * F z)).sum = (c : Int) * (orbit.map F).sum := by
  induction orbit with
  | nil => simp
  | cons x xs ih =>
    have h := hc x (by simp)
    have t := ih (fun z hz => hc z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, h, t, Int.mul_add]

private theorem sumAppend (x y : List Int) : (x ++ y).sum = x.sum + y.sum := by
  induction x with
  | nil => simp
  | cons a t ih => simp [ih, Int.add_assoc]

-- The flattened blocks list the endpoint pairs. K can be any path-length kernel.
theorem orbitComparison (K : P → Nat) (F : P → Int) (blocks : List (List P))
    (test : ∀ b ∈ blocks, (∃ c, ∀ z ∈ b, K z = c) ∧ (b.map F).sum ≤ 0) :
    (blocks.flatten.map (fun z => (K z : Int) * F z)).sum ≤ 0 := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨⟨c, hc⟩, hF⟩ := test b (by simp)
    have tail := ih (fun t ht => test t (by simp [ht]))
    simp only [List.flatten_cons, List.map_append, sumAppend, constantWeight K F c b hc]
    exact Int.add_nonpos (Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_zero_le c) hF) tail

#print axioms orbitComparison
end Adam.EndpointOrbits
