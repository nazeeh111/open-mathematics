import Residual

namespace UniversalInvolutionGroup

private def conjugatedMark (selected : Fin n → Bool) (c i : Fin n) : Universal n :=
  if selected i then (canonical n).groupLaws.conj (gen i) (gen c) else gen i

private def partialConjugationModel (selected : Fin n → Bool) (c : Fin n) :
    Model n (Universal n) :=
  (canonical n).rename (conjugatedMark selected c) (by
    intro i
    unfold conjugatedMark
    split
    · exact (canonical n).groupLaws.conj_square_one ((canonical n).genSq i) (gen c)
    · exact (canonical n).genSq i)

/-- Conjugate each selected mark by the mark indexed by c. -/
def partialConjugation (selected : Fin n → Bool) (c : Fin n) : Universal n → Universal n :=
  lift (partialConjugationModel selected c)

theorem partialConjugation_gen (selected : Fin n → Bool) (c i : Fin n) :
    partialConjugation selected c (gen i) =
      if selected i then (canonical n).groupLaws.conj (gen i) (gen c) else gen i := rfl

theorem partialConjugation_one (selected : Fin n → Bool) (c : Fin n) :
    partialConjugation selected c one = one := rfl

theorem partialConjugation_mul (selected : Fin n → Bool) (c : Fin n) (x y : Universal n) :
    partialConjugation selected c (mul x y) =
      mul (partialConjugation selected c x) (partialConjugation selected c y) :=
  (lift_preserves (partialConjugationModel selected c)).2.2.1 x y

theorem partialConjugation_inv (selected : Fin n → Bool) (c : Fin n) (x : Universal n) :
    partialConjugation selected c (inv x) = inv (partialConjugation selected c x) :=
  (lift_preserves (partialConjugationModel selected c)).2.2.2 x

theorem partialConjugation_conj (selected : Fin n → Bool) (c : Fin n) (x g : Universal n) :
    partialConjugation selected c ((canonical n).groupLaws.conj x g) =
      (canonical n).groupLaws.conj (partialConjugation selected c x)
        (partialConjugation selected c g) := by
  change partialConjugation selected c (mul (inv g) (mul x g)) = _
  rw [partialConjugation_mul, partialConjugation_mul, partialConjugation_inv]
  rfl

theorem partialConjugation_involutive (selected : Fin n → Bool) (c : Fin n)
    (hc : selected c = false) (x : Universal n) :
    partialConjugation selected c (partialConjugation selected c x) = x := by
  let f := partialConjugation selected c
  have hgen (i : Fin n) : f (f (gen i)) = gen i := by
    have hc' : f (gen c) = gen c := by
      simp only [f, partialConjugation_gen, hc, Bool.false_eq_true, ↓reduceIte]
    cases hi : selected i
    · simp [f, partialConjugation_gen, hi]
    · have hi' : f (gen i) = (canonical n).groupLaws.conj (gen i) (gen c) := by
        simp [f, partialConjugation_gen, hi]
      rw [hi']
      change partialConjugation selected c ((canonical n).groupLaws.conj (gen i) (gen c)) = _
      rw [partialConjugation_conj]
      change (canonical n).groupLaws.conj (f (gen i)) (f (gen c)) = _
      rw [hi', hc', GroupLaws.conj_comp]
      have hs : (canonical n).groupLaws.mul (gen c) (gen c) = (canonical n).groupLaws.one :=
        (canonical n).genSq c
      rw [hs]
      have h1 : (canonical n).groupLaws.inv (canonical n).groupLaws.one =
          (canonical n).groupLaws.one :=
        (canonical n).groupLaws.inverse_unique ((canonical n).oneMul one)
      unfold GroupLaws.conj
      rw [h1, GroupLaws.mulOne, GroupLaws.oneMul]
  have hpres : Preserves (canonical n) (fun y => f (f y)) := by
    refine ⟨rfl, hgen, ?_, ?_⟩
    · intro a b
      change f (f (mul a b)) = mul (f (f a)) (f (f b))
      simp only [f, partialConjugation_mul]
    · intro a
      change f (f (inv a)) = inv (f (f a))
      simp only [f, partialConjugation_inv]
  have hid : Preserves (canonical n) id := ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have he := (unique_lift (canonical n) _ hpres).trans (unique_lift (canonical n) _ hid).symm
  exact congrFun he x

/-- Multiplicativity together with this bijectivity gives an automorphism. -/
theorem partialConjugation_bijective (selected : Fin n → Bool) (c : Fin n)
    (hc : selected c = false) :
    (∀ {x y}, partialConjugation selected c x = partialConjugation selected c y → x = y) ∧
    (∀ y, ∃ x, partialConjugation selected c x = y) := by
  have h := partialConjugation_involutive selected c hc
  refine ⟨?_, fun y => ⟨partialConjugation selected c y, h y⟩⟩
  intro x y hxy
  exact (h x).symm.trans ((congrArg (partialConjugation selected c) hxy).trans (h y))

/-- Conjugate only the mark indexed by d. -/
def partialConjugationSingle (c d : Fin n) : Universal n → Universal n :=
  partialConjugation (fun i => i == d) c

theorem partialConjugationSingle_gen (c d i : Fin n) :
    partialConjugationSingle c d (gen i) =
      if i == d then (canonical n).groupLaws.conj (gen i) (gen c) else gen i := rfl

theorem partialConjugationSingle_involutive (c d : Fin n) (hcd : c ≠ d)
    (x : Universal n) :
    partialConjugationSingle c d (partialConjugationSingle c d x) = x :=
  partialConjugation_involutive (fun i => i == d) c (by simp [hcd]) x

end UniversalInvolutionGroup
