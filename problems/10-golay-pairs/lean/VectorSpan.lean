import Std

/-! A dimension-independent specification of the unsigned minimum/XOR
elimination used within each lane of the length-164 search. -/
namespace VectorSpan

/-- An XOR of a sublist. Zero columns and repetitions are allowed. -/
def span : List Nat → Nat → Prop
  | [], t => t = 0
  | c :: cs, t => span cs t ∨ span cs (t ^^^ c)

def project (c y : Nat) := min y (y ^^^ c)
def pick (c y : Nat) := decide (y ^^^ c < y)

private theorem shuffle (a b c : Nat) :
    a ^^^ b ^^^ c = a ^^^ c ^^^ b := by
  rw [Nat.xor_assoc, Nat.xor_comm b c, ← Nat.xor_assoc]

private theorem bit_1 (y : Nat) : pick 1 y = y.testBit 0 := by
  have hd : (y ^^^ 1) / 2 = y / 2 := by rw [Nat.xor_div_two]; simp
  have hm : (y ^^^ 1) % 2 = 1 ↔ ¬(y % 2 = 1) := by simp
  unfold pick
  rw [Nat.testBit_zero]
  have e : (y ^^^ 1 < y) = (y % 2 = 1) := propext (by omega)
  simp [e]

private theorem drop_low (c y : Nat) (h : 1<c) :
    pick c y = pick (c/2) (y/2) := by
  have hn : (y ^^^ c) / 2 ≠ y / 2 := by
    rw [Nat.xor_div_two]
    intro he
    have he' := congrArg (fun u => y/2 ^^^ u) he
    simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at he'
    omega
  have e : (y ^^^ c < y) = ((y ^^^ c)/2 < y/2) := propext (by omega)
  simp only [pick,e,Nat.xor_div_two]

theorem pick_xor (c y z : Nat) :
    pick c (y ^^^ z) = (pick c y ^^ pick c z) := by
  induction c using Nat.strongRecOn generalizing y z with
  | ind c ih =>
    by_cases h0 : c=0
    · simp [pick,h0]
    by_cases h1 : c=1
    · subst c
      rw [bit_1,bit_1,bit_1,Nat.testBit_xor]
    have hc : 1<c := by omega
    rw [drop_low _ _ hc,drop_low c y hc,drop_low c z hc,Nat.xor_div_two]
    exact ih (c/2) (by omega) _ _

private theorem as_pick (c y : Nat) :
    project c y = if pick c y then y ^^^ c else y := by
  simp only [project,pick,decide_eq_true_eq]
  split <;> omega

theorem project_xor (c y z : Nat) :
    project c (y ^^^ z) = project c y ^^^ project c z := by
  rw [as_pick,as_pick,as_pick,pick_xor]
  cases pick c y <;> cases pick c z <;> simp only [Bool.false_xor,Bool.true_xor,
    Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_false]
  · rw [Nat.xor_assoc]
  · rw [shuffle]
  · rw [← Nat.xor_assoc, shuffle y c z,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem projected_span (c : Nat) (cs : List Nat) (t : Nat) :
    span (cs.map (project c)) (project c t) ↔ span (c::cs) t := by
  induction cs generalizing t with
  | nil =>
    simp only [List.map_nil,span,project]
    omega
  | cons a cs ih =>
    rw [List.map_cons,span,←project_xor,ih,ih]
    simp only [span,shuffle t c a]
    simp only [or_assoc,or_left_comm,or_comm]

/-- Each pivot projects all remaining columns and the target, independently
in each lane. Only the final target needs to be read. -/
def residual (cs : List Nat) (t : Nat) : Nat :=
  match cs with
  | [] => t
  | c::rest => residual (rest.map (project c)) (project c t)
termination_by cs.length
decreasing_by simp

theorem residual_zero (cs : List Nat) (t : Nat) :
    residual cs t = 0 ↔ span cs t := by
  suffices ∀ k (l : List Nat) y, l.length = k → (residual l y = 0 ↔ span l y) from
    this cs.length cs t rfl
  intro k
  induction k with
  | zero =>
    intro l y hl
    cases l with
    | nil => simp [residual,span]
    | cons => simp at hl
  | succ k ih =>
    intro l y hl
    cases l with
    | nil => simp at hl
    | cons c rest =>
      have size : (rest.map (project c)).length = k := by simpa using hl
      rw [residual,ih _ _ size,projected_span]

#print axioms residual_zero
end VectorSpan
