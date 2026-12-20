import Prolong

/-! The diagonal and auxiliary permutations used in the phase
construction. Both the row index and the value at the selected cell
have the same form with a single exceptional field multiplier. -/
namespace Balance.Phases.Offset

variable {I F A : Type*} [DecidableEq F]

def labels (first second : Equiv.Perm I) (special : F)
    (g : Equiv.Perm F) (c : I × F) : I × F :=
  (if c.2 = special then second c.1 else first c.1, g c.2)

lemma covers [Fintype I] [Fintype F] (first second : Equiv.Perm I)
    (special : F) (g : Equiv.Perm F) :
    Function.Bijective (labels first second special g) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hy : x = y := g.injective (congrArg Prod.snd h)
  subst y
  have he := congrArg Prod.fst h
  by_cases hx : x = special
  · simp only [labels,hx,if_true] at he
    rw [second.injective he]
  · simp only [labels,hx,if_false] at he
    rw [first.injective he]

variable (aux : Equiv.Perm I) (s : A → F) (f : A → Equiv.Perm F)

def pick (a : A) := labels (Equiv.refl I) aux (s a) (f a)

theorem disjoint (hs : Function.Injective s) (hn : ∀ i, aux i ≠ i)
    (ho : ∀ a b x, x ≠ s a → x ≠ s b → f a x = f b x → a = b)
    (c : I × F) : Function.Injective (fun a => pick aux s f a c) := by
  intro a b he
  have h₁ := congrArg Prod.fst he
  have h₂ : f a c.2 = f b c.2 := congrArg Prod.snd he
  change (if c.2 = s a then aux c.1 else c.1) =
    (if c.2 = s b then aux c.1 else c.1) at h₁
  by_cases u : c.2 = s a <;> by_cases v : c.2 = s b
  · exact hs (u.symm.trans v)
  · rw [if_pos u, if_neg v] at h₁
    exact False.elim (hn _ h₁)
  · rw [if_neg u, if_pos v] at h₁
    exact False.elim (hn _ h₁.symm)
  · exact ho _ _ _ u v h₂

theorem selection [Fintype I] [Fintype F] (hs : Function.Injective s)
    (hn : ∀ i, aux i ≠ i)
    (ho : ∀ a b x, x ≠ s a → x ≠ s b → f a x = f b x → a = b)
    (B : (I × F) → (I × F) → I × F)
    (first second : Equiv.Perm I) (g : A → Equiv.Perm F)
    (hit : ∀ a c, B (pick aux s f a c) c = labels first second (s a) (g a) c) :
    Nonempty (System B A) := by
  let U : A → Equiv.Perm (I × F) :=
    fun a => Equiv.ofBijective _ (covers (Equiv.refl I) aux (s a) (f a))
  have hu (a : A) (c : I × F) : U a c = pick aux s f a c := rfl
  have col (a : A) (i : I × F) :
      B i ((U a).symm i) = labels first second (s a) (g a) ((U a).symm i) := by
    rw [← hit, ← hu, Equiv.apply_symm_apply]
  refine ⟨⟨fun a => (U a).symm, ?_, ?_⟩⟩
  · intro i a b eq
    change (U a).symm i = (U b).symm i at eq
    have eq' : U a ((U a).symm i) = U b ((U a).symm i) := by
      rw [Equiv.apply_symm_apply, eq, Equiv.apply_symm_apply]
    exact disjoint aux s f hs hn ho ((U a).symm i) eq'
  · intro a
    apply Finite.injective_iff_bijective.mp
    intro i j he
    change B i ((U a).symm i) = B j ((U a).symm j) at he
    rw [col,col] at he
    exact (U a).symm.injective ((covers first second (s a) (g a)).injective he)

/-- The map x ↦ a - x, replacing the unique zero by the omitted
value a. Take x to be the inverse of the symbol multiplier. -/
def patch {K : Type*} [AddCommGroup K] [DecidableEq K] (a : K) (x : K) : K :=
  if x = a then a else a - x

theorem patch_nonzero {K : Type*} [AddCommGroup K] [DecidableEq K]
    {a x : K} (ha : a ≠ 0) : patch a x ≠ 0 := by
  unfold patch
  split
  · exact ha
  · next h => exact sub_ne_zero.mpr (Ne.symm h)

theorem patch_input {K : Type*} [AddCommGroup K] [DecidableEq K]
    {a x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : patch a x = patch a y) :
    x = y := by
  unfold patch at h
  split at h <;> split at h
  · exact ‹x = a›.trans ‹y = a›.symm
  · have he := congrArg (fun z => a - z) h
    exact False.elim (hy (by simpa using he.symm))
  · have he := congrArg (fun z => a - z) h
    exact False.elim (hx (by simpa using he))
  · have he := congrArg (fun z => a - z) h
    simpa using he

end Balance.Phases.Offset
