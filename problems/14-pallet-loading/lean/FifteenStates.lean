import FifteenCuts

/-! An additive certificate for guillotine trees with 3 by 5 tiles.
Each horizontal tile scores 10 and each vertical tile scores 9.
At height h the rate is the maximum of 2x+3y for 3x+5y≤h.
We track only deficits up to five. Heights with the same rule share
a tag. For height thirteen the rule forces an even deficit. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen.State

def rate : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | 3 | 4 => 2
  | 5 => 3
  | 6 | 7 => 4
  | 8 => 5
  | 9 | 10 => 6
  | 11 => 7
  | _ => 8

def tag : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | 3 | 4 => 3
  | 5 => 5
  | 6 | 7 => 6
  | 8 => 8
  | 9 => 9
  | 10 | 12 => 10
  | 11 => 11
  | _ => 13

def Near (s w d : ℕ) :=
  if s=0 then d=0
  else if s=3 then d=2*(w%5)
  else if s=5 then (d=0 ↔ w%3=0) ∧ (d=0 ∨ d=3 ∨ d=5)
  else if s=6 then
    (d=0 ∧ w%5=0) ∨ (d=3 ∧ w%5=3) ∨ (d=4 ∧ w%5=1)
  else if s=8 then (d%2=0 ↔ w%3=0) ∧ d≠1
  else if s=9 then d=0 ∧ w%5=0
  else if s=10 then d=0
  else if s=11 then True
  else d%2=0

/-- A horizontal cut can only have a small deficit at width at least
six when the rates add without loss. These are all resulting tag
transitions in increasing order of the two heights. -/
abbrev Move (i j k : ℕ) :=
  (i=0 ∧ j=k) ∨ (i=0 ∧ j=9 ∧ k=10) ∨ (i=0 ∧ j=10 ∧ k=13) ∨ k=11 ∨
  (i=3 ∧ j=3 ∧ k=6) ∨ (i=3 ∧ j=5 ∧ k=8) ∨
  (i=3 ∧ j=6 ∧ (k=9 ∨ k=10)) ∨ (i=3 ∧ j=9 ∧ (k=10 ∨ k=13)) ∨
  (i=3 ∧ j=10 ∧ k=13) ∨ (i=5 ∧ j=5 ∧ k=10) ∨
  (i=5 ∧ j=8 ∧ k=13) ∨ (i=6 ∧ j=6 ∧ (k=10 ∨ k=13))

private theorem heights : ∀ x y : Fin 14, x.val≤y.val → x.val+y.val≤13 →
    rate x.val+rate y.val≤rate (x.val+y.val) ∧
    (rate x.val+rate y.val=rate (x.val+y.val) →
      Move (tag x.val) (tag y.val) (tag (x.val+y.val))) := by decide

variable {h t i j z w u d e : ℕ}

/-- Disjoint widths at a common height add both deficits. -/
theorem beside (a : Near i w d) (b : Near i u e) (small : d+e≤5) :
    Near i (w+u) (d+e) := by
  by_cases h₀ : i=0
  · subst i
    simp [Near] at a b ⊢
    omega
  by_cases h₃ : i=3
  · subst i
    change d=2*(w%5) at a
    change e=2*(u%5) at b
    change d+e=2*((w+u)%5)
    rw [a,b,← mul_add,Nat.add_mod,Nat.mod_eq_of_lt (by omega : w%5+u%5<5)]
  by_cases h₅ : i=5
  · subst i
    change (d=0 ↔ w%3=0) ∧ (d=0 ∨ d=3 ∨ d=5) at a
    change (e=0 ↔ u%3=0) ∧ (e=0 ∨ e=3 ∨ e=5) at b
    change ((d+e)=0 ↔ (w+u)%3=0) ∧ ((d+e)=0 ∨ (d+e)=3 ∨ (d+e)=5)
    rcases (show d=0 ∨ e=0 by omega) with x|x
    · rw [x,zero_add,Nat.add_mod,a.1.mp x,zero_add,Nat.mod_mod]
      exact b
    · rw [x,add_zero,Nat.add_mod,b.1.mp x,add_zero,Nat.mod_mod]
      exact a
  by_cases h₆ : i=6
  · subst i
    change (d=0 ∧ w%5=0) ∨ (d=3 ∧ w%5=3) ∨ (d=4 ∧ w%5=1) at a
    change (e=0 ∧ u%5=0) ∨ (e=3 ∧ u%5=3) ∨ (e=4 ∧ u%5=1) at b
    change ((d+e)=0 ∧ (w+u)%5=0) ∨ ((d+e)=3 ∧ (w+u)%5=3) ∨ ((d+e)=4 ∧ (w+u)%5=1)
    rcases (show (d=0 ∧ w%5=0) ∨ (e=0 ∧ u%5=0) by omega) with ⟨x,y⟩|⟨x,y⟩
    · rw [x,zero_add,Nat.add_mod,y,zero_add,Nat.mod_mod]
      exact b
    · rw [x,add_zero,Nat.add_mod,y,add_zero,Nat.mod_mod]
      exact a
  by_cases h₈ : i=8
  · subst i
    change (d%2=0 ↔ w%3=0) ∧ d≠1 at a
    change (e%2=0 ↔ u%3=0) ∧ e≠1 at b
    change ((d+e)%2=0 ↔ (w+u)%3=0) ∧ (d+e)≠1
    refine ⟨?_,by omega⟩
    rcases (show d%2=0 ∨ e%2=0 by omega) with x|x
    · rw [Nat.add_mod d e,Nat.add_mod w u,x,a.1.mp x,zero_add,zero_add,Nat.mod_mod,Nat.mod_mod]
      exact b.1
    · rw [Nat.add_mod d e,Nat.add_mod w u,x,b.1.mp x,add_zero,add_zero,Nat.mod_mod,Nat.mod_mod]
      exact a.1
  by_cases h₉ : i=9
  · subst i
    change d=0 ∧ w%5=0 at a
    change e=0 ∧ u%5=0 at b
    change (d+e)=0 ∧ (w+u)%5=0
    rw [a.1,b.1,Nat.add_mod,a.2,b.2]
    decide
  by_cases h₁₀ : i=10
  · subst i
    simp [Near] at a b ⊢
    omega
  by_cases h₁₁ : i=11
  · subst i; simp [Near]
  simp only [Near,if_neg h₀,if_neg h₃,if_neg h₅,if_neg h₆,if_neg h₈,if_neg h₉,
    if_neg h₁₀,if_neg h₁₁] at a b ⊢
  rw [Nat.add_mod,a,b]

private theorem join (r : Move i j z) (a : Near i w d) (b : Near j w e)
    (small : d+e≤5) : Near z w (d+e) := by
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | rfl |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩
  · have zero : d=0 := a
    rwa [zero,zero_add]
  all_goals simp [Near] at a b ⊢ <;> omega

theorem rate_le (cap : h+t≤13) : rate h+rate t≤rate (h+t) := by
  rcases le_total h t with le|le
  · exact (heights ⟨h,by omega⟩ ⟨t,by omega⟩ le cap).1
  · rw [add_comm,add_comm h t]
    exact (heights ⟨t,by omega⟩ ⟨h,by omega⟩ le (by dsimp only; omega)).1

theorem above (cap : h+t≤13) (eq : rate h+rate t=rate (h+t))
    (a : Near (tag h) w d) (b : Near (tag t) w e)
    (small : d+e≤5) : Near (tag (h+t)) w (d+e) := by
  rcases le_total h t with le|le
  · exact join ((heights ⟨h,by omega⟩ ⟨t,by omega⟩ le cap).2 eq) a b small
  · rw [add_comm h t,add_comm d e]
    rw [add_comm h t] at cap
    rw [add_comm,add_comm h t] at eq
    exact join ((heights ⟨t,by omega⟩ ⟨h,by omega⟩ le cap).2 eq) b a (by omega)

#print axioms beside
#print axioms rate_le
#print axioms above
end PalletLoading.Support.Sampling.Profile.Fifteen.State
