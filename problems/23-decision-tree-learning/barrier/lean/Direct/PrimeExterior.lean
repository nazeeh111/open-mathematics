import Direct.PrimeSigned
import Direct.PrimeCharge

/-! A union bound over all prime zero patterns of the exterior
coefficient. The patterns counted here are actual specializations
that force a value, not merely locations in a leading term. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

set_option maxHeartbeats 1600000
variable {I J : Type} [DecidableEq I] [Fintype I] {D B T S : Finset I}
    {P : J → Finset I} {x : J → Input I} {A : Finset J} {f g : Fn I}
    {n a k : ℕ} {q : ℝ} {i : I} {b : Bool} {y : Input I}

def zeros (g : Fn I) := portion (univ : Finset (Pattern I)) fun p =>
  Prime g p.1 p.2 ∧ p.2 = trim p.1 p.2 ∧ g p.2 = false

theorem zero_prim (g : Fn I) : Valid (zeros g) Prod.fst Prod.snd g := by
  refine ⟨?_,fun j hj => (in_portion.mp hj).2.1⟩
  intro p hp r hr eq agree
  have a := (in_portion.mp hp).2.2.1
  have d := (in_portion.mp hr).2.2.1
  have left : p = record p.1 r.2 :=
    canonical p r.2 a (fun i hi => (agree i hi).symm)
  rw [left,eq]
  exact (canonical r r.2 d (fun _ _ => rfl)).symm

theorem zero_subface {z : Input I} (all : ∀ y, Agrees T y z → g y = false) :
    ∃ p ∈ zeros g, p.1 ⊆ T ∧ Agrees p.1 z p.2 := by
  let E := T.powerset.filter fun R => Mono g R z
  have value := all z (fun _ _ => rfl)
  have mem : T ∈ E :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      fun y hy => (all y hy).trans value.symm⟩
  obtain ⟨S,inE,minim⟩ := exists_min_image E card ⟨T,mem⟩
  obtain ⟨sub,mono⟩ := mem_filter.mp inE
  have le := mem_powerset.mp sub
  have prime : Prime g S z := by
    refine ⟨mono,fun U small h => ?_⟩
    have cmp := minim U (mem_filter.mpr ⟨mem_powerset.mpr (small.trans le),h⟩)
    exact le_of_eq (eq_of_subset_of_card_le small cmp).symm
  have trimOk : trim S z = trim S (trim S z) := by
    funext i
    by_cases h : i ∈ S <;> simp [trim,fixBits,h]
  refine ⟨record S z,?_,le,fun i hi => (agree_trim S z i hi).symm⟩
  exact in_portion.mpr ⟨mem_univ _,
    prime.transfer (agree_trim S z),trimOk,(mono _ (agree_trim S z)).trans value⟩

theorem exterior_zero (ih : Earlier I D.card) (data : Uses D f) (low : Low a f)
    (ok : Fits a q) (v : Valid A P x f) (sub : B ⊆ D) (big : 3 ≤ B.card)
    (enough : (B.card:ℝ)+2 ≤ q) (inside : T ⊆ B) (ne : T.Nonempty)
    (inc : Includes A P x T y) (outside : Uses (D \ B) g)
    (degree : Low k g) (small : k < B.card) (seen : ∃ y, g y = true)
    (all : ∀ j ∈ A, forces B (P j) (x j) g false) :
    total q A P ≤ weightP q T * ((k:ℝ)/B.card) := by
  have size := shrink_card sub (card_pos.mp (show 0 < B.card by omega))
  have limit := zero_total ih size outside degree seen small big enough (zero_prim g)
    (fun _ hj => (in_portion.mp hj).2.2.2)
  let matchP := fun (p : Pattern I) (j : J) => p.1 ⊆ P j \ B ∧ Agrees p.1 (x j) p.2
  have uses : ∀ j ∈ A, ∃ p ∈ zeros g, matchP p j :=
    fun j hj => zero_subface (all j hj)
  refine (union_total (P := P) ok.pos _ matchP uses).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left limit (weightP_nonneg ok.pos T))
  unfold total
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have sh : p.1 ⊆ D \ B := ((zero_prim g).2 _ hp).support outside
  have dis : Disjoint T p.1 :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (sh h')).2 (inside h)
  have common : Includes (portion A (matchP p)) P x (T ∪ p.1) (fixBits T y p.2) := by
    intro j hj
    obtain ⟨aj,matchJ⟩ := in_portion.mp hj
    obtain ⟨t,fixed⟩ := inc j aj
    refine ⟨union_subset t (matchJ.1.trans sdiff_subset),?_⟩
    intro i hi
    rcases mem_union.mp hi with m | m
    · exact (fixed i m).trans (if_pos m).symm
    exact (matchJ.2 i m).trans (if_neg (disjoint_right.mp dis m)).symm
  have e := earlier_pins ih data low ok (v.sub (portion_sub _ _)) common
    (ne.mono subset_union_left)
  rw [show weightP q (T ∪ p.1) = weightP q T * weightP q p.1 by
    unfold weightP; rw [card_union_of_disjoint dis,pow_add]] at e
  exact e

theorem exterior (ih : Earlier I D.card) (data : Uses D f) (low : Low a f)
    (ok : Fits a q) (v : Valid A P x f) (sub : B ⊆ D) (big : 3 ≤ B.card)
    (enough : (B.card:ℝ)+2 ≤ q) (inside : T ⊆ B) (ne : T.Nonempty)
    (inc : Includes A P x T y) (outside : Uses (D \ B) g)
    (degree : Low k g) (small : k < B.card) (seen : ∃ y, g y ≠ b)
    (all : ∀ j ∈ A, forces B (P j) (x j) g b) :
    total q A P ≤ weightP q T * ((k:ℝ)/B.card) := by
  let G := fun v => g v ^^ b
  have dataG : Uses (D \ B) G := fun u v h => by simp only [G,outside u v h]
  have lowG : Low k G := low_xor degree (constant k b)
  obtain ⟨u,hu⟩ := seen
  have trueG : G u = true :=
    (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide) _ _ hu
  refine exterior_zero ih data low ok v sub big enough inside ne inc dataG lowG small ⟨u,trueG⟩ ?_
  intro j hj z same
  simp [G,all j hj z same]

end Direct.Primes
