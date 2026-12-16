import Direct.Pivots

/-!
A finite disjoint refinement in which no fully pivotal signal
has an unknown prefix. The construction allows new signals to
become fully pivotal during a restriction.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Pivots
open Graphs

set_option maxHeartbeats 1600000
variable {I B : Type}

/-- The children correspond to all possible nonempty fibers of
the projection onto T. The next projection may depend on the fiber. -/
inductive Pieces (good : Finset (Input I) → Prop) : Finset (Input I) → Prop
  | leaf (C) (ok : good C) : Pieces good C
  | refine (C) (T : Finset I) (children : ∀ x ∈ C, Pieces good (slice C T x)) :
      Pieces good C

def frozen (C : Finset (Input I)) (T : Finset I) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ i ∈ T, x i = y i

structure Blocks (B I : Type) (h : ℕ) where
  whole : B → Finset I
  observe : B → Finset I
  disjoint : ∀ i j, i ≠ j → Disjoint (whole i) (whole j)
  length : ∀ i, (whole i).card = 2*h
  subset : ∀ i, observe i ⊆ whole i
  width : ∀ i, (observe i).card = h

variable {h v : ℕ} (D : Blocks B I h) {C : Finset (Input I)} {S : Finset I}

def Ready (v : ℕ) (C : Finset (Input I)) : Prop :=
  Affine C ∧ ∃ S : Finset I, Graph C S ∧ S.card ≤ 2*v ∧
    ∀ i, D.whole i ⊆ S → frozen C (D.observe i)

variable [DecidableEq I]

theorem rank_bound (done : Finset B) (paid : S.card ≤ v + done.card*h)
    (seen : ∀ i ∈ done, D.whole i ⊆ S) : S.card ≤ 2*v := by
  have dis : Set.PairwiseDisjoint (done : Set B) D.whole :=
    fun i _ j _ ne => D.disjoint i j ne
  have sub : done.biUnion D.whole ⊆ S := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    exact seen i hi h
  have bound := card_le_card sub
  rw [card_biUnion dis] at bound
  simp only [D.length,sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  rw [show done.card * (2*h) = 2*(done.card*h) by ring] at bound
  omega

variable [Fintype I] [Fintype B] [DecidableEq B]

theorem process (fuel : ℕ) (done : Finset B)
    (left : Fintype.card B ≤ done.card + fuel)
    (aff : Affine C) (gr : Graph C S)
    (paid : S.card ≤ v + done.card*h)
    (seen : ∀ i ∈ done, D.whole i ⊆ S ∧ frozen C (D.observe i)) :
    Pieces (Ready D v) C := by
  induction fuel generalizing done C S with
  | zero =>
    have full : done = univ := eq_univ_of_card done (by
      have := card_le_univ done
      omega)
    exact .leaf C ⟨aff,S,gr,rank_bound D done paid (fun i hi => (seen i hi).1),
      fun i _ => (seen i (by rw [full]; simp)).2⟩
  | succ fuel ih =>
    by_cases more : ∃ b ∉ done, D.whole b ⊆ S
    · obtain ⟨b,hb,all⟩ := more
      refine .refine C (D.observe b) ?_
      intro x hx
      obtain ⟨P,sub,size,pgraph⟩ := expose_many gr aff hx (D.observe b)
      have num := card_insert_of_not_mem hb
      have expense : P.card ≤ v + (insert b done).card*h := by
        rw [num,Nat.succ_mul]
        rw [D.width] at size
        omega
      refine ih (insert b done) (by omega) (slice_affine aff) pgraph expense ?_
      intro i hi
      rcases mem_insert.mp hi with rfl|old
      · refine ⟨all.trans sub,?_⟩
        intro y hy z hz k hk
        exact ((slice_iff.mp hy).2 k hk).trans ((slice_iff.mp hz).2 k hk).symm
      refine ⟨(seen i old).1.trans sub,?_⟩
      intro y hy z hz
      exact (seen i old).2 y (slice_iff.mp hy).1 z (slice_iff.mp hz).1
    refine .leaf C ⟨aff,S,gr,rank_bound D done paid (fun i hi => (seen i hi).1),?_⟩
    intro i all
    exact (seen i (by by_contra miss; exact more ⟨i,miss,all⟩)).2

theorem refine_affine (aff : Affine C) (gr : Graph C S) :
    Pieces (Ready D S.card) C :=
  process D (Fintype.card B) ∅ (by simp) aff gr (by simp) (by simp)

end Direct.Pivots
