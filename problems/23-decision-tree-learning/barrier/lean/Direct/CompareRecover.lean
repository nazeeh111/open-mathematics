import Direct.CompareCollect

/-! Recovery of each heavy prefix from an isolating assignment. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def active (t : DT I) (j : I) (B : Pattern I) : Finset (Input I) :=
  univ.filter fun x => matchesPins B x ∧ t.run x ≠ t.run (atBit x j (!(x j)))

theorem same_active {t : DT I} {j : I} {A B : Pattern I} (ok : isolates t j A B) :
    active t j B = active t j A := by
  ext x
  simp only [active,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨ok.2 x _ (by intro i ne; simp [atBit,ne]) e m,e⟩
  rintro ⟨m,e⟩
  exact ⟨fun i b z => m _ _ (ok.1 z),e⟩

/-- For every tested mask, retain every implied literal
and only literals with small one-sided error.  Express errors as numbers
of input words, without probability notation. -/
def accurate (t : DT I) (j : I) (h : ℕ) (pick : Pattern I → Pattern I) :=
  ∀ B : Pattern I, B.card + 1 ≤ uses j t → (∀ b, (j,b) ∉ B) →
    (∀ i b, i ≠ j → (∀ x ∈ active t j B, x i = b) → (i,b) ∈ pick B) ∧
    (∀ p ∈ pick B, (misses (active t j B) p).card ≤ h)

/-- Applied to empirical screening on the simultaneous accuracy event.
Subassignments include all earlier prefixes of the same occurrence. -/
theorem recover {t : DT I} {j : I} {A : Pattern I} {M h : ℕ}
    {pick : Pattern I → Pattern I} (a : A ∈ prefixes j t)
    (big : M + (Fintype.card I*2)*h ≤ (active t j A).card)
    (good : accurate t j h pick) :
    ∃ B, B ⊆ A ∧ B.card + 1 ≤ uses j t ∧
      active t j B = active t j A ∧ A ⊆ pick B ∧ M * 2^(pick B).card ≤ 2^(Fintype.card I) := by
  obtain ⟨B,ok,k⟩ := isolator a
  have eq := same_active ok
  have rich : M + (Fintype.card I*2)*h ≤ (active t j B).card := by rw [eq];exact big
  obtain ⟨get,errs⟩ := good B k (fun b v => unasked _ a b (ok.1 v))
  refine ⟨B,ok.1,k,eq,?_,?_⟩
  · rintro ⟨i,b⟩ v
    apply get
    · rintro rfl
      exact unasked _ a _ v
    intro x hx
    rw [eq] at hx
    exact (mem_filter.mp hx).2.1 _ _ v
  have num : (pick B).card ≤ Fintype.card I*2 := by
    simpa only [Fintype.card_prod,Fintype.card_bool] using card_le_univ (pick B)
  exact count_pins (survive errs ((Nat.add_le_add_left
    (Nat.mul_le_mul_right h num) M).trans rich))

end Direct.Compare
