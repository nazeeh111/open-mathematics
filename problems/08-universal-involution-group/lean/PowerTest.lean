import PowerPack

/-!
The square and the commutator square are computed from conditional
words. All bits of each input batch are handled by the same identities.
-/

namespace UniversalInvolutionGroup.PC.Power.Batch

def sqList (a : Index → Nat) : Factors :=
  let w := normal a letters
  w ++ w

def commList (a : Two → Nat) : Factors :=
  let l := normal (fun i => a (.inl i)) letters
  let r := normal (fun i => a (.inr i)) letters
  l.reverse ++ (r.reverse ++ (l ++ r))

def pairList (a : Two → Nat) : Factors :=
  let z := ordered (commList a)
  z ++ z

def checkBatch (s : Factors) (a : Index → Nat) : Bool :=
  (ordered s).map Prod.snd == letters.map a

variable {A : Type} (C : Coordinates table A) (k : Nat)

theorem checked_bits {s : Factors} {a : Index → Nat}
    (checked : checkBatch s a = true) (i : Index) :
    atBit i (C.encode (value C k s)).val = Grid.bit a k i := by
  have he := ordered_sound C k s
  have e : ordered s = normal a letters := by
    have h : (ordered s).map Prod.snd = letters.map a := beq_iff_eq.mp checked
    have g : ∀ u : Factors, u.map Prod.snd = (u.map Prod.fst).map a →
        u = normal a (u.map Prod.fst) := by
      intro u
      induction u with
      | nil => intro; rfl
      | cons u l ih =>
        simp only [List.map_cons, List.cons.injEq]
        rintro ⟨e,tail⟩
        change u :: l = (u.1,a u.1) :: normal a (l.map Prod.fst)
        rw [← e, ← ih tail]
    rw [← he.1] at h ⊢
    exact g _ h
  rw [← he.2, e, value_input, encode_input]

theorem sq_checked {a : Index → Nat} {b : Index → Nat}
    (checked : checkBatch (sqList a) b = true) (i : Index) :
    sqBit C i (input (Grid.bit a k)) = Grid.bit b k i := by
  have h := checked_bits C k checked i
  simp only [sqList, value_append, value_input] at h
  exact h

theorem pair_checked {a : Two → Nat} {b : Index → Nat}
    (checked : checkBatch (pairList a) b = true) (i : Index) :
    pairBit C i (both (Grid.bit a k)) = Grid.bit b k i := by
  have h := checked_bits C k checked i
  simp only [pairList, value_append, (ordered_sound C k (commList a)).2] at h
  simp only [commList, value_append, value_reverse, value_input] at h
  exact h

#print axioms pair_checked
#print axioms sq_checked

end UniversalInvolutionGroup.PC.Power.Batch
