import PCSpec

/-!
Weight filtration on Boolean coordinate functions. Collecting conditional
group factors in increasing order preserves the filtration. This uses the
actual commutator table and the two inverse laws for normal forms. It
does not assume that arbitrary involutions satisfy a pair law.
-/

namespace UniversalInvolutionGroup.PC.Power

variable {n : Nat} {A X I : Type} {D : Data n}

structure Graded (D : Data n) : Prop where
  tail : ∀ i j, j < i → ∀ k ∈ word n (D.tail i j),
    i < k ∧ D.weight i + D.weight j ≤ D.weight k

/-- A Boolean expression of bounded weighted degree. Addition is XOR,
multiplication is conjunction. -/
inductive Polynomial (v : I → X → Bool) (cost : I → Nat) : Nat → (X → Bool) → Prop
  | zero (d) : Polynomial v cost d (fun _ => false)
  | one : Polynomial v cost 0 (fun _ => true)
  | var (i) : Polynomial v cost (cost i) (v i)
  | xor {a b d} : Polynomial v cost d a → Polynomial v cost d b →
      Polynomial v cost d (fun x => a x ^^ b x)
  | prod {a b d e} : Polynomial v cost d a → Polynomial v cost e b →
      Polynomial v cost (d+e) (fun x => a x && b x)
  | lift {a d e} : Polynomial v cost d a → d ≤ e → Polynomial v cost e a

def condGen (C : Coordinates D A) (i : Fin n) (b : Bool) : A :=
  if b then C.g i else C.G.one

theorem addGen (C : Coordinates D A) (i : Fin n) (b c : Bool) :
    C.G.mul (condGen C i b) (condGen C i c) = condGen C i (b ^^ c) := by
  have sq : C.G.mul (C.g i) (C.g i) = C.G.one := C.sq i
  cases b <;> cases c <;> simp [condGen, C.G.oneMul, C.G.mulOne, sq]

theorem swapGen (C : Coordinates D A) (i j : Fin n) (ji : j < i) (b c : Bool) :
    C.G.mul (condGen C i b) (condGen C j c) =
      C.G.mul (condGen C j c) (C.G.mul (condGen C i b)
        (if b && c then repr C.G C.g (D.tail i j) else C.G.one)) := by
  cases b <;> cases c <;> simp only [condGen, Bool.false_eq_true, if_false, if_true,
    Bool.and_false, Bool.false_and, Bool.true_and, C.G.oneMul, C.G.mulOne]
  rw [← C.row i j ji, GroupLaws.comm, ← C.G.assoc (C.g i), C.G.mulInv,
    C.G.oneMul, ← C.G.assoc (C.g j), C.G.mulInv, C.G.oneMul]

variable {v : I → X → Bool} {cost : I → Nat} {C : Coordinates D A}

/-- A word with conditional factors drawn from a specified suffix. -/
inductive Generated (C : Coordinates D A) (v : I → X → Bool) (cost : I → Nat)
    (s : List (Fin n)) : (X → A) → Prop
  | nil : Generated C v cost s (fun _ => C.G.one)
  | cons (i) (hi : i ∈ s) {b : X → Bool} (hb : Polynomial v cost (D.weight i) b)
      {f} (hf : Generated C v cost s f) :
      Generated C v cost s (fun x => C.G.mul (condGen C i (b x)) (f x))

theorem conditional_word {b : X → Bool} {s : List (Fin n)}
    (l : List (Fin n)) (hb : ∀ i ∈ l, i ∈ s ∧ Polynomial v cost (D.weight i) b)
    {f : X → A} (hf : Generated C v cost s f) :
    Generated C v cost s (fun x =>
      C.G.mul (if b x then eval C.G C.g l else C.G.one) (f x)) := by
  induction l with
  | nil =>
    have e : (fun x => C.G.mul (if b x then eval C.G C.g [] else C.G.one) (f x)) = f := by
      funext x
      simp [eval, C.G.oneMul]
    rw [e]
    exact hf
  | cons i l ih =>
    obtain ⟨hi, hp⟩ := hb i List.mem_cons_self
    have t := Generated.cons i hi hp (ih (fun j hj => hb j (List.mem_cons_of_mem _ hj)))
    have e (x : X) :
        C.G.mul (if b x then eval C.G C.g (i :: l) else C.G.one) (f x) =
        C.G.mul (condGen C i (b x))
          (C.G.mul (if b x then eval C.G C.g l else C.G.one) (f x)) := by
      cases h : b x <;> simp [condGen, h, eval, C.G.assoc, C.G.oneMul]
    simp only [e]
    exact t

/-- Move a single coordinate to the left. No assumption of uniqueness
of words in the ambient alphabet is used here. -/
theorem gather (gr : Graded D) {i : Fin n} {s : List (Fin n)}
    (after : ∀ j ∈ s, i < j) (closed : ∀ j ∈ s, ∀ k, j < k → k ∈ s)
    {f : X → A} (hf : Generated C v cost (i :: s) f) :
    ∃ b : X → Bool, ∃ r : X → A, Polynomial v cost (D.weight i) b ∧
      Generated C v cost s r ∧
      ∀ x, f x = C.G.mul (condGen C i (b x)) (r x) := by
  induction hf with
  | nil =>
    exact ⟨fun _ => false, fun _ => C.G.one, .zero _, .nil, fun _ => (C.G.oneMul _).symm⟩
  | @cons j hj a ha f _ ih =>
    obtain ⟨b, r, hb, hr, he⟩ := ih
    rcases List.mem_cons.mp hj with eq | mem
    · subst j
      refine ⟨_, r, .xor ha hb, hr, ?_⟩
      intro x
      dsimp only
      rw [he, ← C.G.assoc, addGen]
    · have ij := after j mem
      have hrow (k : Fin n) (hk : k ∈ word n (D.tail j i)) :
          k ∈ s ∧ Polynomial v cost (D.weight k) (fun x => a x && b x) := by
        have step := gr.tail j i ij k hk
        exact ⟨closed j mem k step.1, .lift (.prod ha hb) step.2⟩
      have more := conditional_word (word n (D.tail j i)) hrow hr
      refine ⟨b, _, hb, .cons j mem ha more, ?_⟩
      intro x
      dsimp only
      rw [he, ← C.G.assoc, swapGen C j i ij]
      simp only [C.G.assoc, repr]

def selected (C : Coordinates D A) (s : List (Fin n)) (p : Fin n → X → Bool) (x : X) : A :=
  eval C.G C.g (s.filter (fun i => p i x))

theorem collect (gr : Graded D) (s : List (Fin n)) (sorted : s.Pairwise (· < ·))
    (closed : ∀ j ∈ s, ∀ k, j < k → k ∈ s) {f : X → A}
    (hf : Generated C v cost s f) :
    ∃ p : Fin n → X → Bool, (∀ i, Polynomial v cost (D.weight i) (p i)) ∧
      ∀ x, f x = selected C s p x := by
  induction s generalizing f with
  | nil =>
    refine ⟨fun _ _ => false, fun _ => .zero _, ?_⟩
    cases hf with
    | nil => intro; rfl
    | cons i hi => simp at hi
  | cons i s ih =>
    obtain ⟨after, sort⟩ := List.pairwise_cons.mp sorted
    have upper (j) (hj : j ∈ s) (k) (lt : j < k) : k ∈ s := by
      have hh := closed j (List.mem_cons_of_mem _ hj) k lt
      rcases List.mem_cons.mp hh with rfl | mem
      · have iji := after j hj
        omega
      · exact mem
    obtain ⟨b, r, hb, hr, eq⟩ := gather gr after upper hf
    obtain ⟨p, hp, ep⟩ := ih sort upper hr
    let q : Fin n → X → Bool := fun j => if j = i then b else p j
    refine ⟨q, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        simpa [q] using hb
      · simpa [q, h] using hp j
    intro x
    have rest : s.filter (fun j => q j x) = s.filter (fun j => p j x) := by
      apply List.filter_congr
      intro j hj
      have iji := after j hj
      have hne : j ≠ i := by omega
      simp [q, hne]
    rw [eq, ep]
    unfold selected
    rw [List.filter_cons, rest]
    cases h : b x <;> simp [h, q, condGen, eval, C.G.oneMul]

theorem fin_mem (j : Fin n) : j ∈ List.finRange n := by
  simp [List.finRange]

theorem fin_order (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [List.getElem_finRange]
  exact lt

def mask (s : List (Fin n)) (p : Fin n → Bool) : Nat :=
  s.foldr (fun i r => if p i then 2 ^ i.val ||| r else r) 0

theorem mask_bit (s : List (Fin n)) (p : Fin n → Bool) (i : Fin n) :
    (mask s p).testBit i.val = true ↔ i ∈ s ∧ p i = true := by
  induction s with
  | nil => simp [mask]
  | cons j s ih =>
    change (if p j then 2 ^ j.val ||| mask s p else mask s p).testBit i.val = true ↔ _
    by_cases eq : j = i
    · subst j
      cases h : p i <;> simp [h, ih, Nat.testBit_or, Nat.testBit_two_pow]
    · have ne := Ne.symm eq
      have nv : j.val ≠ i.val := fun e => eq (Fin.ext e)
      cases h : p j <;> simp [h, ih, Nat.testBit_or, Nat.testBit_two_pow, ne, nv]

/-- The coordinate of any filtered word has weighted degree at most
the weight of the coordinate, as a function of its input bits. -/
theorem coordinate_weight (gr : Graded D) {f : X → A}
    (hf : Generated C v cost (List.finRange n) f) (i : Fin n) :
    Polynomial v cost (D.weight i) (fun x => (C.encode (f x)).val.testBit i.val) := by
  obtain ⟨p, hp, eq⟩ := collect gr _ (fin_order n) (fun _ _ k _ => fin_mem k) hf
  have e : (fun x => (C.encode (f x)).val.testBit i.val) = p i := by
    funext x
    let m : Fin (2 ^ n) := ⟨mask (List.finRange n) (fun j => p j x) % (2 ^ n),
      Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have bm (j : Fin n) : m.val.testBit j.val = p j x := by
      apply Bool.eq_iff_iff.mpr
      simp only [m, Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and,
        mask_bit, fin_mem, true_and]
    have ew : word n m.val = (List.finRange n).filter (fun j => p j x) :=
      List.filter_congr (fun j _ => bm j)
    have decode : repr C.G C.g m.val = f x := by
      rw [repr, ew, eq]
      rfl
    rw [← decode, C.encode_decode]
    exact bm i
  rw [e]
  exact hp i

#print axioms coordinate_weight

end UniversalInvolutionGroup.PC.Power
