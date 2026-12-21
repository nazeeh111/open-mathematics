import Direct.ComparePaths

/-! A separating partial assignment uses at most one pin per competing occurrence. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

theorem apart_extend {A B : Pattern I} (h : apartPins A B) (d : I × Bool) :
    apartPins (insert d A) (insert d B) := by
  obtain ⟨i,b,a,c⟩ := h
  exact ⟨i,b,mem_insert_of_mem a,mem_insert_of_mem c⟩

theorem separated (t : DT I) {j : I} {A B : Pattern I}
    (a : A ∈ prefixes j t) (b : B ∈ prefixes j t) (e : A ≠ B) : apartPins A B := by
  induction t generalizing A B with
  | leaf => simp [prefixes] at a
  | ask i l r hl hr =>
    rw [prefixes] at a b
    by_cases same : i = j
    · simp only [if_pos same,mem_singleton] at a b
      exact (e (a.trans b.symm)).elim
    simp only [if_neg same,mem_union,mem_image] at a b
    rcases a with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ <;> rcases b with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · exact apart_extend (hl hx hy (fun v => e (by rw [v]))) _
    · exact ⟨i,false,mem_insert_self _ _,mem_insert_self _ _⟩
    · exact ⟨i,true,mem_insert_self _ _,mem_insert_self _ _⟩
    exact apart_extend (hr hx hy (fun v => e (by rw [v]))) _

def isolates (t : DT I) (j : I) (A B : Pattern I) :=
  B ⊆ A ∧ ∀ x y : Input I, (∀ i, i ≠ j → x i = y i) →
    t.run x ≠ t.run y → matchesPins B x → matchesPins A x

theorem isolator {t : DT I} {j : I} {A : Pattern I}
    (a : A ∈ prefixes j t) :
    ∃ B, isolates t j A B ∧ B.card + 1 ≤ uses j t := by
  let R := (prefixes j t).erase A
  have sep (z : ↥R) : ∃ i b, (i,b) ∈ A ∧ (i,!b) ∈ z.val := by
    obtain ⟨ne,q⟩ := mem_erase.mp z.property
    exact separated t a q ne.symm
  choose i b mem using sep
  let B := univ.image (fun z : ↥R => (i z,b z))
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    exact (mem z).1
  · intro x y close diff keep
    obtain ⟨D,hd,p⟩ := on_path t close diff
    by_cases e : D = A
    · exact e ▸ p
    let z : ↥R := ⟨D,mem_erase.mpr ⟨e,hd⟩⟩
    have val : x (i z) = b z := keep _ _ (mem_image_of_mem _ (mem_univ z))
    have bad := p _ _ (mem z).2
    rw [val] at bad
    cases q : b z <;> simp [q] at bad
  have size : B.card ≤ R.card := by
    simpa only [card_univ,Fintype.card_coe] using
      (card_image_le (s := univ) (f := fun z : ↥R => (i z,b z)))
  exact (Nat.add_le_add_right size 1).trans
    ((card_erase_add_one a).le.trans (occurrence_bound t j))

end Direct.Compare
