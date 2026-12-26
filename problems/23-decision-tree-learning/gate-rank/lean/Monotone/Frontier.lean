import Monotone.Reset

/-! Stopping at a prefix-free frontier. A terminal pays against
the constant output, earlier stops against the designated entry.
Repeated questions are allowed. -/

namespace CubeTree.Reset
variable {I : Type} [DecidableEq I] [Fintype I]

inductive Frontier : {d : Nat} → Plan I d → Rule I → Rule I → Nat → Prop where
| label {d : Nat} (v : Bool) (f g : Rule I) :
    Frontier (.stop (d:=d) v) f g (2^d * dist f (fun _ => v))
| early {d : Nat} (i : I) (l r : Rule I) (a b : Plan I d) (f g : Rule I) :
    Frontier (.step i l r a b) f g (2^(d+1) * dist f g)
| later {d : Nat} {i : I} {l r : Rule I} {a b : Plan I d}
    {f : Rule I} {x y : Nat} (g : Rule I) :
    Frontier a (sectionAt f i false) l x →
    Frontier b (sectionAt f i true) r y →
    Frontier (.step i l r a b) f g (x+y)

theorem frontier_bound {d : Nat} {p : Plan I d} {f g : Rule I} {v : Nat}
    (cut : Frontier p f g v) :
    v ≤ 2^d * dist f g + charge p g := by
  induction cut with
  | @label d b f g =>
    rw [charge, ← mul_add]
    exact Nat.mul_le_mul_left _ (triangle _ _ _)
  | early => exact Nat.le_add_right _ _
  | @later d i l r a b f x y g _ _ ih jk =>
    have lo := Nat.mul_le_mul_left (2^d) (triangle (sectionAt f i false)
      (sectionAt g i false) l)
    have hi := Nat.mul_le_mul_left (2^d) (triangle (sectionAt f i true)
      (sectionAt g i true) r)
    have balance := Nat.mul_le_mul_left (2^d) (le_of_eq (halves f g i))
    rw [mul_add] at lo hi balance
    rw [charge, mul_add, pow_succ, mul_assoc]
    omega

theorem true_root {d : Nat} {p : Plan I d} {f : Rule I} {v : Nat}
    (cut : Frontier p f f v) : v ≤ charge p f := by
  have z : dist f f = 0 := by simp [dist]
  simpa [z] using frontier_bound cut

end CubeTree.Reset

namespace CubeTree.Simulation

/-- An input of the smaller problem has a joint realization for the
two evaluations on a set of at least t larger inputs. -/
theorem transfer {X Y : Type} [Fintype X] (u v : X → Bool)
    (f g : Y → Bool) (t : Nat)
    (cover : ∀ y, ∃ a : Finset X, t ≤ a.card ∧
        ∀ x ∈ a, u x = f y ∧ v x = g y)
    (close : (∑ x, if u x = v x then 0 else 1) < t) :
    f = g := by
  classical
  funext y
  by_contra h
  obtain ⟨a,ha,e⟩ := cover y
  have step : a.card = ∑ x ∈ a, if u x = v x then 0 else 1 := by
    calc
      _ = ∑ _x ∈ a, (1 : Nat) := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨h₁,h₂⟩ := e x hx
        simp [h₁,h₂,h]
  have bigger := Finset.sum_le_sum_of_subset
      (f:=fun x => if u x = v x then 0 else (1 : Nat)) (Finset.subset_univ a)
  exact (Nat.not_lt_of_le (ha.trans (step.le.trans bigger))) close

/-- Joint counts in order 00,01,10,11. Positive association rules
out a mandatory decreasing choice. -/
theorem choose_monotone (a b c d t : Nat)
    (lo : 2*t ≤ a+b) (hi : 2*t ≤ c+d) (assoc : b*c ≤ a*d) :
    (t ≤ a ∧ t ≤ d) ∨ (t ≤ a ∧ t ≤ c) ∨ (t ≤ b ∧ t ≤ d) := by
  by_cases ha : t ≤ a
  · omega
  by_cases hd : t ≤ d
  · omega
  have e : a*d < b*c := by
    have h₁ : a < b := by omega
    have h₂ : d < c := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h₂.le)
      (Nat.mul_lt_mul_of_pos_right h₁ (by omega))
  omega

end CubeTree.Simulation
