import PowerWeight

/-!
Polynomial degree bounds for the two functions used in the lower bound.
Inputs are unrestricted Boolean masks. The argument works for the
specified presentation in any group with unique normal forms. In
particular, it does not use the identity on involution pairs.
-/

namespace UniversalInvolutionGroup.PC.Power

variable {n : Nat} {A X I : Type} {D : Data n}
variable {v : I → X → Bool} {cost : I → Nat} {C : Coordinates D A}
variable {s : List (Fin n)} {f h : X → A}

theorem Generated.mul (hf : Generated C v cost s f) (hh : Generated C v cost s h) :
    Generated C v cost s (fun x => C.G.mul (f x) (h x)) := by
  induction hf with
  | nil => simpa only [C.G.oneMul] using hh
  | cons j hj hp _ ih =>
    simp only [C.G.assoc]
    exact .cons j hj hp ih

theorem Generated.inv (hf : Generated C v cost s f) :
    Generated C v cost s (fun x => C.G.inv (f x)) := by
  have one : C.G.inv C.G.one = C.G.one :=
    C.G.inverse_unique (C.G.oneMul C.G.one)
  have sq (i : Fin n) : C.G.inv (C.g i) = C.g i := C.G.inverse_unique (C.sq i)
  have inv (i : Fin n) (b : Bool) : C.G.inv (condGen C i b) = condGen C i b := by
    cases b <;> simp [condGen, one, sq]
  induction hf with
  | nil =>
    simp only [one]
    exact .nil
  | @cons j hj a ha f _ ih =>
    have z : Generated C v cost s (fun x => condGen C j (a x)) := by
      simpa only [C.G.mulOne] using
        (Generated.cons (C := C) j hj ha (Generated.nil (s := s)))
    simp only [C.G.inv_mul, inv]
    exact ih.mul z

theorem Generated.sq (hf : Generated C v cost s f) :
    Generated C v cost s (fun x => square C.G.mul (f x)) :=
  hf.mul hf

theorem Generated.comm (hf : Generated C v cost s f) (hh : Generated C v cost s h) :
    Generated C v cost s (fun x => C.G.comm (f x) (h x)) :=
  hf.inv.mul (hh.inv.mul (hf.mul hh))

theorem generated_selected (C : Coordinates D A) (p : Fin n → X → Bool)
    (hp : ∀ i, Polynomial v cost (D.weight i) (p i)) (s : List (Fin n)) :
    Generated C v cost (List.finRange n) (selected C s p) := by
  induction s with
  | nil => exact .nil
  | cons j l ih =>
    have e : selected C (j :: l) p =
        (fun x => C.G.mul (condGen C j (p j x)) (selected C l p x)) := by
      funext x
      simp only [selected, List.filter_cons]
      cases h : p j x <;> simp [h, eval, condGen, C.G.oneMul]
    rw [e]
    exact .cons j (fin_mem j) (hp j) ih

abbrev atBit (i : Fin n) (x : Nat) := x.testBit i.val

def sqBit (C : Coordinates D A) (i : Fin n) (x : Nat) : Bool :=
  atBit i (C.encode (square C.G.mul (repr C.G C.g x))).val

def pairVar (i : Sum (Fin n) (Fin n)) (x : Nat × Nat) : Bool :=
  Sum.elim (fun j => atBit j x.1) (fun j => atBit j x.2) i

def pairBit (C : Coordinates D A) (i : Fin n) (x : Nat × Nat) : Bool :=
  atBit i (C.encode (square C.G.mul
    (C.G.comm (repr C.G C.g x.1) (repr C.G C.g x.2)))).val

theorem square_weight (C : Coordinates D A) (gr : Graded D) (i : Fin n) :
    Polynomial atBit D.weight (D.weight i) (sqBit C i) := by
  have h := generated_selected (v := atBit) (cost := D.weight) C atBit
    (fun j => .var j) (List.finRange n)
  exact coordinate_weight gr h.sq i

theorem commutator_square_weight (C : Coordinates D A) (gr : Graded D) (i : Fin n) :
    Polynomial pairVar (Sum.elim D.weight D.weight) (D.weight i) (pairBit C i) := by
  have x := generated_selected (v := pairVar) (cost := Sum.elim D.weight D.weight)
    C (fun j => pairVar (.inl j)) (fun j => .var (Sum.inl j)) (List.finRange n)
  have y := generated_selected (v := pairVar) (cost := Sum.elim D.weight D.weight)
    C (fun j => pairVar (.inr j)) (fun j => .var (Sum.inr j)) (List.finRange n)
  exact coordinate_weight gr (x.comm y).sq i

theorem encode_one (C : Coordinates D A) : (C.encode C.G.one).val = 0 := by
  let z : Fin (2 ^ n) := ⟨0, Nat.pow_pos (by decide)⟩
  have ez : repr C.G C.g z.val = C.G.one := by
    have hw : word n z.val = [] := List.filter_eq_nil_iff.mpr (fun i _ => by simp [z])
    rw [repr, hw]
    rfl
  have e := C.encode_decode z
  rw [ez] at e
  exact congrArg Fin.val e

theorem encode_zero_iff (C : Coordinates D A) (x : A) :
    (∀ i : Fin n, atBit i (C.encode x).val = false) ↔ x = C.G.one := by
  constructor
  · intro h
    have t : word n (C.encode x).val = [] := by
      simp only [word]
      exact List.filter_eq_nil_iff.mpr (fun i _ => by simp [show
        (C.encode x).val.testBit i.val = false from h i])
    have e := C.decode_encode x
    rw [repr, t] at e
    exact e.symm
  · rintro rfl i
    simp [atBit, encode_one]

/-- The input masks range over every normal form, including zero.
The test in the hypothesis is now purely about Boolean functions. -/
theorem admissible_iff :
    Admissible D ↔ ∀ {A : Type} (C : Coordinates D A) (x y : Nat),
      (∀ i, sqBit C i x = false) → (∀ i, sqBit C i y = false) →
        ∀ k, pairBit C k (x,y) = false := by
  constructor
  · intro adm A C x y hx hy
    have ex := (encode_zero_iff C _).mp hx
    have ey := (encode_zero_iff C _).mp hy
    have e := adm C _ _ ex ey
    rw [C.G.fourth_product_eq_comm_square ex ey] at e
    exact (encode_zero_iff C _).mpr e
  · intro law A C x y hx hy
    have test (a : A) (ha : square C.G.mul a = C.G.one) :
        ∀ i, sqBit C i (C.encode a).val = false := by
      intro i
      simp [sqBit, C.decode_encode, ha, encode_one, atBit]
    have e := law C _ _ (test x hx) (test y hy)
    simp only [pairBit, C.decode_encode] at e
    rw [C.G.fourth_product_eq_comm_square hx hy]
    exact (encode_zero_iff C _).mp e

#print axioms square_weight
#print axioms commutator_square_weight
#print axioms admissible_iff

end UniversalInvolutionGroup.PC.Power
