import Direct.Refine

/-!
The refinement is disjoint at every step. Count its error on the
original cell, paying for exceptional prefixes on the original cube.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Pivots
open Graphs

set_option maxHeartbeats 1600000
variable {I B : Type} {h v U : ℕ} {C : Finset (Input I)}

def fiber (C : Finset (Input I)) (T : Finset I) (r : T → Bool) :=
  C.filter (fun y => (fun i : T => y i) = r)

theorem fiber_sum (C : Finset (Input I)) (T : Finset I)
    (E : Input I → Prop) [DecidablePred E] :
    ∑ r : T → Bool, ((fiber C T r).filter E).card = (C.filter E).card := by
  simp only [fiber,filter_filter,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases he : E x <;> simp [he]

theorem sum_pieces {goal : Finset (Input I) → Prop} (split : Pieces goal C)
    (E F : Input I → Prop) [DecidablePred E] [DecidablePred F] (k : ℕ)
    (each : ∀ A, goal A → (A.filter E).card ≤ (A.filter F).card*k) :
    (C.filter E).card ≤ (C.filter F).card*k := by
  induction split with
  | leaf A h => exact each A h
  | refine A T _ ih =>
    rw [← fiber_sum A T E,← fiber_sum A T F, Finset.sum_mul]
    apply sum_le_sum
    intro r _
    by_cases ne : (fiber A T r).Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨mem,values⟩ := mem_filter.mp hx
      have eq : fiber A T r = slice A T x := by
        ext y
        rw [slice_iff, fiber, mem_filter, ← values]
        constructor
        · rintro ⟨hm,he⟩
          exact ⟨hm,fun j hj => congrFun he ⟨j,hj⟩⟩
        · rintro ⟨hm,he⟩
          exact ⟨hm,funext (fun j => he j j.property)⟩
      rw [eq]
      exact ih x mem
    simp [not_nonempty_iff_eq_empty.mp ne]

variable (D : Blocks B I h)

def Typical (x : Input I) : Prop :=
  ∀ b, ∃ i ∈ D.observe b, x i = false

def Protected (A : Finset (Input I)) (P : Finset I) : Prop :=
  ∀ b, D.whole b ⊆ P → ∃ i ∈ D.whole b, ∀ y ∈ A, y i = false

theorem stable {P : Finset I} {x : Input I}
    (obs : ∀ b, D.whole b ⊆ P → frozen C (D.observe b)) (hx : x ∈ C)
    (typ : Typical D x) : Protected D C P := by
  intro b all
  obtain ⟨i,hi,hzero⟩ := typ b
  exact ⟨i,D.subset b hi,fun y hy => (obs b all y hy x hx i hi).trans hzero⟩

variable [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
/-- A single union bound on the original cube. -/
theorem exceptional :
    (univ.filter (fun x => ¬ Typical D x)).card * 2^h ≤
      Fintype.card B * Fintype.card (Input I) := by
  let events := fun b => univ.filter fun x : Input I => ∀ i ∈ D.observe b, x i = true
  have sub : univ.filter (fun x => ¬ Typical D x) ⊆ univ.biUnion events := by
    intro x hx
    have fail := (mem_filter.mp hx).2
    unfold Typical at fail
    push_neg at fail
    obtain ⟨b,all⟩ := fail
    refine mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i hi
    exact Bool.eq_true_of_not_eq_false (all i hi)
  have bound := Nat.mul_le_mul_right (2^h) ((card_le_card sub).trans card_biUnion_le)
  rw [Finset.sum_mul] at bound
  refine bound.trans ?_
  have total : ∑ _b : B, Fintype.card (Input I) =
      Fintype.card B * Fintype.card (Input I) := by simp
  rw [←total]
  apply sum_le_sum
  intro b _
  have step := pinned_bound (events b) (D.observe b) (fun _ => true)
    (fun _ hx => (mem_filter.mp hx).2)
  rw [D.width] at step
  exact step

/-- The forcing condition needs to hold only when the exceptional
blocks are protected and the number of pivots is at most twice the
original one. The event E may be any obstruction to recovery. -/
theorem refine_bound {S : Finset I} (aff : Affine C) (gr : Graph C S)
    (E F : Input I → Prop) [DecidablePred E] [DecidablePred F]
    (force : ∀ A : Finset (Input I), ∀ P, Affine A → Graph A P → P.card ≤ 2*S.card →
      Protected D A P → (∃ x ∈ A, Typical D x ∧ E x) →
      ∃ T : Finset I, T.card ≤ U ∧ (∀ i ∈ T, i ∉ P) ∧
        ∃ p, ∀ y ∈ A, Agrees T y p → F y) :
    (C.filter fun x => Typical D x ∧ E x).card ≤ (C.filter F).card * 2^U := by
  apply sum_pieces (refine_affine D aff gr)
  rintro A ⟨ha,P,g,rank,obs⟩
  by_cases some : ∃ x ∈ A, Typical D x ∧ E x
  · obtain ⟨z,hz,tz,hE⟩ := some
    have fixed := stable D obs hz tz
    obtain ⟨T,small,free,p,forcing⟩ := force A P ha g rank fixed ⟨z,hz,tz,hE⟩
    have sub : (A.filter fun y => Agrees T y p) ⊆ A.filter F := by
      intro y hy
      obtain ⟨mem,ok⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem,forcing y mem ok⟩
    exact (card_filter_le _ _).trans ((refill g free p).trans
      (Nat.mul_le_mul (card_le_card sub) (Nat.pow_le_pow_right (by decide) small)))
  have empty : (A.filter fun x => Typical D x ∧ E x) = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro x hx
    exact some ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  simp [empty]

end Direct.Pivots
