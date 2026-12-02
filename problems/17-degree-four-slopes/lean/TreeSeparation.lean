import Std

namespace TreeSeparation

/-- Evaluate base-`base` digits given from least to most significant. -/
def radix (base : Nat) : List Nat → Nat
  | [] => 0
  | digit :: rest => digit + base * radix base rest

theorem radix_injective_at_length {base : Nat} (base_pos : 0 < base)
    {u v : List Nat} (same_length : u.length = v.length)
    (u_bounded : ∀ digit ∈ u, digit < base)
    (v_bounded : ∀ digit ∈ v, digit < base)
    (same_value : radix base u = radix base v) : u = v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b v => simp at same_length
  | cons a u ih =>
      cases v with
      | nil => simp at same_length
      | cons b v =>
          have a_lt := u_bounded a (by simp)
          have b_lt := v_bounded b (by simp)
          have ab : a = b := by
            have same_mod := congrArg (fun value => value % base) same_value
            simpa [radix, Nat.mod_eq_of_lt a_lt, Nat.mod_eq_of_lt b_lt] using same_mod
          subst b
          have tails_value : radix base u = radix base v :=
            Nat.mul_left_cancel base_pos (Nat.add_left_cancel same_value)
          have tails_eq : u = v := ih (by simpa using same_length)
            (fun digit mem => u_bounded digit (by simp [mem]))
            (fun digit mem => v_bounded digit (by simp [mem])) tails_value
          simp [tails_eq]

/-- A root-to-node word represents the center height with denominator
`base ^ (word.length - 1)`. This function returns its numerator. -/
def centerNumerator (base : Nat) (word : List Nat) : Nat :=
  radix base word.reverse

theorem centerNumerator_append (base : Nat) (word : List Nat) (digit : Nat) :
    centerNumerator base (word ++ [digit]) = digit + base * centerNumerator base word := by
  simp [centerNumerator, radix]

/-- Distinct nodes at the same depth have numerators differing by at least one.
With the common positive denominator `base ^ (depth - 1)`, this is the
separation of at least `(1 / base) ^ (depth - 1)` between center heights. -/
theorem fixed_depth_y_separation (D : Nat) {u v : List Nat}
    (same_depth : u.length = v.length) (different : u ≠ v)
    (u_bounded : ∀ digit ∈ u, digit ≤ D)
    (v_bounded : ∀ digit ∈ v, digit ≤ D) :
    let base := 8 * (D + 1)
    centerNumerator base u + 1 ≤ centerNumerator base v ∨
      centerNumerator base v + 1 ≤ centerNumerator base u := by
  let base := 8 * (D + 1)
  have different_values : centerNumerator base u ≠ centerNumerator base v := by
    intro same_value
    apply different
    have reversed : u.reverse = v.reverse := radix_injective_at_length
      (by dsimp [base]; omega) (by simpa using same_depth)
      (fun digit mem => by
        have le_bound := u_bounded digit (by simpa using mem)
        dsimp [base]
        omega)
      (fun digit mem => by
        have le_bound := v_bounded digit (by simpa using mem)
        dsimp [base]
        omega)
      same_value
    simpa using congrArg List.reverse reversed
  change centerNumerator base u + 1 ≤ centerNumerator base v ∨
    centerNumerator base v + 1 ≤ centerNumerator base u
  omega

#print axioms fixed_depth_y_separation

end TreeSeparation
