import NormalizedOddSelectors

namespace PackedOddIdentity
open NormalizedOddSelectors GolaySelector FromGolay Golay

/-- Ordinary carryless product, by consuming exactly w bits of the first factor. -/
def product : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | w+1,a,b => (if a.testBit 0 then b else 0) ^^^ (product w (a>>>1) b <<< 1)

private theorem zeroMul (f : Coefficients) (k : Nat) : mul (fun _ => false) f k = false := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [mul,tail,Bool.false_and,Bool.false_xor] using ih

theorem coefficient (w a b k : Nat) (h : a<2^w) :
    (product w a b).testBit k = mul a.testBit b.testBit k := by
  induction w generalizing a k with
  | zero =>
    have ha : a=0 := by simpa using h
    subst a
    have hf : (0:Nat).testBit=(fun _ => false) := by funext i; simp
    simp [product,hf,zeroMul]
  | succ w ih =>
    have hs : a>>>1<2^w := by
      rw [Nat.pow_succ] at h
      rw [Nat.shiftRight_eq_div_pow]; change a/2<2^w; omega
    have ht : tail a.testBit=(a>>>1).testBit := by
      funext i; simp [tail,Nat.testBit_shiftRight,Nat.add_comm]
    cases k with
    | zero =>
      rw [product,Nat.testBit_xor,Nat.testBit_shiftLeft,mul]
      cases q : a.testBit 0 <;> simp [q]
    | succ k =>
      rw [product,Nat.testBit_xor,Nat.testBit_shiftLeft,mul,ht]
      simp only [Nat.le_add_left,decide_true,Bool.true_and,Nat.add_sub_cancel,ih _ k hs]
      cases q : a.testBit 0 <;> simp [q]

private theorem unitBits (n : Nat) : (2^n-1 : Nat).testBit=unitRow n := by
  funext i; exact Nat.testBit_two_pow_sub_one n i

/-- The exact ordinary polynomial equality tested on a full selector pair. -/
theorem integer_identity (p s t : Nat) (d : Data p s t) :
    (product (2*p) s t ^^^ product (2*p) (2^(2*p)-1) (s &&& t)) = 2^(2*p-1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h : 2^(2*p)-1<2^(2*p) := by have := Nat.two_pow_pos (2*p); omega
  rw [Nat.testBit_xor,coefficient _ _ _ _ d.s_bound,coefficient _ _ _ _ h,unitBits,Nat.testBit_two_pow]
  have hs : (s &&& t).testBit=(fun i => s.testBit i && t.testBit i) := by
    funext i; exact Nat.testBit_and s t i
  rw [hs]
  simpa only [eq_comm] using d.eqn k

/-- A hypothetical length-146 pair has a normalized realization and bounded
selectors passing the precise full product identity, with the required mirrored folds. -/
theorem candidate146 (x y : Row) (hx : binary 146 x) (hy : binary 146 y)
    (hc : complementary 146 x y) :
    ∃ a b s t, binary 146 a ∧ binary 146 b ∧ complementary 146 a b ∧
      (∀ i, i<146 → s.testBit i = decide (a i=b i)) ∧
      (∀ i, i<146 → t.testBit i = decide (a i=b (145-i))) ∧
      Data 73 s t ∧ (product 146 s t ^^^ product 146 (2^146-1) (s &&& t))=2^145 ∧
      (∀ i, i<73 → (fold 73 s).testBit i=(fold 73 s).testBit (72-i)) ∧
      (∀ i, i<73 → (fold 73 t).testBit i=(fold 73 t).testBit (72-i)) ∧
      (fold 73 s).testBit 36=true ∧ (fold 73 t).testBit 36=true := by
  obtain ⟨a,b,s,t,ha,hb,hab,hs,ht,d⟩ := from_binary 73 (by decide) x y hx hy hc
  exact ⟨a,b,s,t,ha,hb,hab,hs,ht,d,integer_identity 73 s t d,fold_mirror 73 s d.s_mirror,
    fold_mirror 73 t d.t_mirror,fold_center 73 s (by decide) d.s_mirror,
    fold_center 73 t (by decide) d.t_mirror⟩

#print axioms candidate146
end PackedOddIdentity
