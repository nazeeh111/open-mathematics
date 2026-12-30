import PowerGrid

/-!
Exclude pairs inside designated blocks of coordinates when forming
the test grid. This optimization applies only after an independent
proof that a square-one element obeys the exclusion.
-/

namespace UniversalInvolutionGroup.PC.Power.Grid

variable {I : Type} {w : I → Nat} {n d : Nat} {a : Column I} {ban : I → List I}
  {s : List I} {x : I → Bool}

def Compatible (ban : I → List I) (x : I → Bool) :=
  ∀ i, x i = true → ∀ j ∈ ban i, x j = false

theorem Compatible.down (h : Compatible ban x) (y : I → Bool) (sub : Subinput y x) :
    Compatible ban y := by
  intro i hi j hj
  have e := h i (sub i hi) j hj
  apply Bool.eq_false_iff.mpr
  intro p
  have := sub j p
  simp [e] at this

def prior (a : Column I) (l : List I) :=
  l.foldr (fun j acc => a j ||| acc) 0

def usable (a : Column I) (ban : I → List I) (n : Nat) (i : I) :=
  let b := 2^n - 1
  b ^^^ (b &&& prior a (ban i))

theorem prior_clear {k : Nat} (h : ∀ j ∈ s, bit a k j = false) :
    (prior a s).testBit k = false := by
  induction s with
  | nil => simp [prior]
  | cons i s ih =>
    change (a i ||| prior a s).testBit k = false
    rw [Nat.testBit_or, Bool.or_eq_false_iff]
    exact ⟨h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

theorem permitted (nr : ∀ i, i ∉ ban i)
    (order : s.Pairwise (fun i j => j ∉ ban i))
    (compat : Compatible ban x) {k : Nat} (hk : k < n)
    (outside : ∀ i ∈ s, ∀ j ∈ ban i, j ∉ s → bit a k j = x j) :
    Permit a (usable a ban n) k x s := by
  induction s with
  | nil => trivial
  | cons i s ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    constructor
    · intro hi
      have zero : (prior a (ban i)).testBit k = false := by
        apply prior_clear
        intro j hj
        have out : j ∉ i :: s := by
          intro j'
          rcases List.mem_cons.mp j' with rfl | hj'
          · exact nr _ hj
          · exact first j hj' hj
        exact (outside i List.mem_cons_self j hj out).trans (compat i hi j hj)
      simp [usable, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hk, zero]
    · intro e
      apply ih tail
      intro t ht j hj hn
      by_cases hji : j = i
      · exact hji.symm ▸ e
      · exact outside t (List.mem_cons_of_mem _ ht) j hj (by simp [hji,hn])

theorem sparse_coverage (all : ∀ i, i ∈ s) (nr : ∀ i, i ∉ ban i)
    (order : s.Pairwise (fun i j => j ∉ ban i))
    (checked : checks w a (usable a ban n) n d s = true)
    (compat : Compatible ban x) (cost : charge w x s ≤ d) :
    ∃ k < n, bit a k = x :=
  coverage all checked x (fun _ hk =>
    permitted nr order compat hk (fun _ _ j _ no => (no (all j)).elim)) cost

#print axioms sparse_coverage

end UniversalInvolutionGroup.PC.Power.Grid
