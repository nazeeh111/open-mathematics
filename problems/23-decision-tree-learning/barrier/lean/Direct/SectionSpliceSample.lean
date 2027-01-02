import Direct.SectionSpliceCert
import Direct.SectionSpliceSwitch

/-!
# Six evaluations per universal word

Two copies of the input coordinates supply independent words. In a masked
test the first word borrows from the second off the block and mask. Testing
two positive labels and one negative splice therefore needs three event
evaluations. For an anchor event each one uses two target labels.
The same sample tests relevance and recovers a proposed switch.
-/

open Finset UniformBarrier
namespace Direct.Section.Splice

variable {I J : Type} {d : ℕ} {E f : Event I} {W : J → Input (I ⊕ I)}

def first (z : Input (I ⊕ I)) : Input I := fun i => z (.inl i)

def second (z : Input (I ⊕ I)) : Input I := fun i => z (.inr i)

theorem Universal.first {J : Type} {V : J → Input (I ⊕ I)} [DecidableEq I]
    (h : Universal V d) : Universal (fun j => Splice.first (V j)) d := by
  intro S size x
  obtain ⟨j, hj⟩ := h (S.image Sum.inl) (card_image_le.trans size) (Sum.elim x x)
  exact ⟨j, fun i hi => hj _ (mem_image_of_mem _ hi)⟩

variable [DecidableEq I]

def test (E : Event I) (C M : Finset I) : Event (I ⊕ I) := fun z =>
  let y := second z
  let x := splice (C ∪ M) (first z) y
  E x && E y && !(E (splice C x y))

theorem test_iff (E : Event I) (C M : Finset I) :
    (∃ z, test E C M z = true) ↔ Failure E C M := by
  simp only [test, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨z, ⟨hx, hy⟩, bad⟩
    exact ⟨_, _, hx, hy, bad, fun i hc hm => by simp [splice, hc, hm]⟩
  rintro ⟨x, y, hx, hy, bad, eq⟩
  refine ⟨Sum.elim x y, ?_⟩
  have e : splice (C ∪ M) x y = x := by
    funext i
    by_cases hi : i ∈ C ∪ M
    · simp [splice, hi]
    have out := not_or.mp (mt mem_union.mpr hi)
    simp [splice, hi, eq i out.1 out.2]
  change (E (splice (C ∪ M) x y) = true ∧ E y = true) ∧
    E (splice C (splice (C ∪ M) x y) y) = false
  rw [e]
  exact ⟨⟨hx, hy⟩, bad⟩

theorem Certified.test (c : Certified E (d+d)) (C M : Finset I) :
    Certified (Splice.test E C M) (6*d) := by
  have left : Copies (first (I := I)) := ⟨Sum.inl, fun _ _ _ h => h⟩
  have right : Copies (second (I := I)) := ⟨Sum.inr, fun _ _ _ h => h⟩
  have both := left.splice right (C ∪ M)
  have mixed := both.splice right C
  rw [show 6*d = ((d+d)+(d+d))+(d+d) by omega]
  exact ((c.copy both).combine (c.copy right) Bool.and).combine (c.copy mixed)
    (fun a b => a && !b)

theorem Certified.observed (c : Certified f d) (i j : I) (U : Finset I) (w : Input I) :
    Certified (Splice.observed f (fun x => Splice.edge f i (Splice.splice U w x)) j) (6*d) := by
  have k := (c.edge i).splice U w
  rw [show 6*d = ((d+d)+(d+d))+(d+d) by omega]
  exact ((c.edge j).combine (k.pin j false) Bool.and).combine (k.pin j true) Bool.and

variable [Fintype J]

def sampled (W : J → Input (I ⊕ I)) (E : Event I) : Query I := fun C M =>
  decide (∃ j, test E C M (W j) = true)

theorem Universal.exact (h : Universal W (6*d)) (c : Certified E (d+d)) :
    Exact E (sampled W E) := by
  intro C M
  rw [sampled, decide_eq_true_eq, h.hit (c.test C M), test_iff]

def visible (W : J → Input (I ⊕ I)) (E : Event I) (i : I) : Bool :=
  decide (∃ j, edge E i (first (W j)) = true)

theorem Universal.visible (h : Universal W (6*d)) (c : Certified E (d+d)) (i : I) :
    Splice.visible W E i = true ↔ Essential E i := by
  rw [Splice.visible, decide_eq_true_eq, Essential]
  exact h.first.hit ((c.edge i).weaken (by omega))

variable [Fintype I]

/-- Estimate no probabilities. The existence of a changing edge with
both endpoints active is tested exactly. -/
def names (W : J → Input (I ⊕ I)) (f : Event I) (i : I) (w : Input I) (U : Finset I) :=
  univ.filter fun j => ∃ k,
    observed f (fun x => edge f i (splice U w x)) j (first (W k)) = true

theorem Universal.names (h : Universal W (6*d)) (c : Certified f d)
    {B U : Finset I} {i : I} {w : Input I}
    (sw : Switch f B) (used : ∀ j ∈ B, Essential f j)
    (correct : ∀ x, edge f i (splice U w x) = true ↔ Active f B x) :
    Splice.names W f i w U = B := by
  ext j
  rw [Splice.names, mem_filter, and_iff_right (mem_univ _),
    h.first.hit (c.observed i j U w), sw.observed_iff used correct]

end Direct.Section.Splice
