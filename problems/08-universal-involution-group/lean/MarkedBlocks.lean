import ColourDescent

/-!
From the three-mark complement to unrestricted conjugators.

The colours are attached to words in the original universal group, never
to representatives in a quotient. This distinction matters if an image
identifies two words of different parities.
-/

namespace UniversalInvolutionGroup.ColourDescent

abbrev Comark := Fin 3

def rest (i : Mark) (j : Comark) : Mark :=
  ⟨(i.val ^^^ (j.val + 1)) % 4, Nat.mod_lt _ (by decide)⟩

theorem rest_shift : ∀ i j, shift i (rest i j) = j.val + 1 := by decide

def pos (i j : Mark) : Comark := ⟨((shift i j - 1) % 3), Nat.mod_lt _ (by decide)⟩

theorem rest_onto (i j : Mark) (ne : j ≠ i) : ∃ k, rest i k = j :=
  ⟨pos i j, (by decide : ∀ p q : Mark, q ≠ p → rest p (pos p q) = q) i j ne⟩

def inclusion (i : Mark) : Model 3 G4 :=
  (canonical 4).rename (fun j => gen (rest i j)) (fun j => (canonical 4).genSq (rest i j))

def embed (i : Mark) := lift (inclusion i)

theorem embed_mul (i : Mark) (x y : Universal 3) :
    embed i (mul x y) = mul (embed i x) (embed i y) :=
  (lift_preserves (inclusion i)).2.2.1 _ _

theorem embed_inv (i : Mark) (x : Universal 3) :
    embed i (inv x) = inv (embed i x) := (lift_preserves (inclusion i)).2.2.2 _

theorem embed_mark (i : Mark) (j : Comark) :
    embed i (gen j) = gen (rest i j) := rfl

theorem embed_conj (i : Mark) (x y : Universal 3) :
    embed i ((canonical 3).groupLaws.conj x y) = U.conj (embed i x) (embed i y) := by
  change embed i (mul (inv y) (mul x y)) = _
  rw [embed_mul, embed_mul, embed_inv]
  rfl

theorem embed_comm (i : Mark) (x y : Universal 3) :
    embed i ((canonical 3).groupLaws.comm x y) = U.comm (embed i x) (embed i y) := by
  change embed i (mul (inv x) ((canonical 3).groupLaws.conj x y)) = _
  rw [embed_mul, embed_inv, embed_conj]
  rfl

theorem embed_square (i : Mark) {x : Universal 3} (h : square mul x = one) :
    square mul (embed i x) = one := (embed_mul i _ _).symm.trans (congrArg (embed i) h)

namespace Image

variable (Q : Image A)

/-- Only elements of the three-generator complement are tested. -/
def ComplementTest : Prop := ∀ (i : Mark) (x : Universal 3), colour i (embed i x) ≠ 0 →
  Q.G.Commutes (Q.mark i) (Q.atWord i (embed i x))

theorem complement_pair (test : Q.ComplementTest) (i : Mark) (x y : Universal 3)
    (ne : colour i (embed i x) ≠ colour i (embed i y)) :
    Q.G.Commutes (Q.atWord i (embed i x)) (Q.atWord i (embed i y)) := by
  have nc : colour i (embed i (mul y (inv x))) ≠ 0 := by
    rw [embed_mul, embed_inv, colour_mul, colour_inv]
    intro he
    have he' := congrArg (fun v => v ^^^ colour i (embed i x)) he
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at he'
    exact ne he'.symm
  have h := Q.G.commutes_conj (test i _ nc) (Q.π (embed i x))
  rw [← Q.atMul, embed_mul, embed_inv] at h
  have cancel : mul (mul (embed i y) (inv (embed i x))) (embed i x) = embed i y :=
    U.conj_inv_cancel _ _
  rw [cancel] at h
  exact h

inductive Block (i : Mark) (c : Nat) : A → Prop where
  | basis (x : Universal 3) (hx : colour i (embed i x) = c) : Block i c (Q.atWord i (embed i x))
  | mul {x y} : Block i c x → Block i c y → Block i c (Q.G.mul x y)
  | inv {x} : Block i c x → Block i c (Q.G.inv x)

theorem blocks_commute (test : Q.ComplementTest) {i : Mark} {c d : Nat}
    (ne : c ≠ d) {x y : A} (hx : Q.Block i c x) (hy : Q.Block i d y) :
    Q.G.Commutes x y := by
  induction hx with
  | basis u hu =>
    induction hy with
    | basis v hv =>
      apply Q.complement_pair test i u v
      rwa [hu, hv]
    | mul _ _ hs ht => exact Q.G.commutes_mul hs ht
    | inv _ hs => exact Q.G.commutes_inv hs
  | mul _ _ hs ht => exact (Q.G.commutes_mul hs.symm ht.symm).symm
  | inv _ hs => exact (Q.G.commutes_inv hs.symm).symm

theorem block_zero (i : Mark) : Q.Block i 0 (Q.mark i) := by
  have h : Q.Block i 0 (Q.atWord i one) := .basis one rfl
  rwa [Q.atOne] at h

theorem block_step (test : Q.ComplementTest) {i : Mark} {c : Nat} {x : A}
    (hx : Q.Block i c x) (j : Mark) :
    Q.Block i (c ^^^ shift i j) (Q.G.conj x (Q.mark j)) := by
  by_cases he : j = i
  · subst j
    rw [shift, Nat.xor_self, Nat.xor_zero]
    by_cases h : c = 0
    · subst c
      exact .mul (.inv (Q.block_zero i)) (.mul hx (Q.block_zero i))
    · rw [Q.G.conjugate_fixed (Q.blocks_commute test h hx (Q.block_zero i))]
      exact hx
  obtain ⟨k, rfl⟩ := rest_onto i j he
  induction hx with
  | basis u hu =>
    have eq : Q.G.conj (Q.atWord i (embed i u)) (Q.mark (rest i k)) =
        Q.atWord i (embed i (mul u (gen k))) := by
      rw [embed_mul, embed_mark, Q.atMul]
    rw [eq]
    apply Block.basis
    rw [embed_mul, embed_mark, colour_mul, hu, colour_mark]
  | mul _ _ hs ht =>
    rw [Q.G.conj_mul]
    exact .mul hs ht
  | inv _ hs =>
    rw [Q.G.conj_inv]
    exact .inv hs

theorem block_all (test : Q.ComplementTest) (i : Mark) (x : G4) :
    Q.Block i (colour i x) (Q.atWord i x) := by
  refine induction_on_marks (fun w => Q.Block i (colour i w) (Q.atWord i w)) ?_ ?_ x
  · change Q.Block i 0 (Q.atWord i one)
    rw [Q.atOne]
    exact Q.block_zero i
  · intro w j hw
    rw [colour_mul, colour_mark, Q.atMul]
    exact Q.block_step test hw j

theorem separated_of_complement (test : Q.ComplementTest) : Q.Separated :=
  fun i x y h => Q.blocks_commute test h (Q.block_all test i x) (Q.block_all test i y)

theorem collapse_of_complement (test : Q.ComplementTest) (x : A) : x = Q.G.one :=
  Q.collapse (Q.separated_of_complement test) x

end Image
end UniversalInvolutionGroup.ColourDescent
