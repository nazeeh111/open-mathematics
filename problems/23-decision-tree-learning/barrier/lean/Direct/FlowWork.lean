import Direct.FlowList

/-! An explicit bound for nonzero updates from retained vertices.
Enumerating all nine-step extensions also costs only a polynomial factor. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

variable {I : Type} [DecidableEq I] [Fintype I] {a t k : ℕ} {f : Fn I}
  {p z : Pattern I} {P T : Finset I} {x : Input I}

def neighbors (p : Pattern I) : Finset (Pattern I) :=
  insert p ((univ : Finset (I × Bool)).image (fun z => extend z p))

def ball (p : Pattern I) : ℕ → Finset (Pattern I)
  | 0 => {record p.1 p.2}
  | k+1 => (ball p k).biUnion neighbors

theorem neighbor_limit (p : Pattern I) :
    (neighbors p).card ≤ 2*Fintype.card I+1 := by
  apply le_trans (card_insert_le _ _)
  apply Nat.add_le_add_right
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]

theorem ball_limit (p : Pattern I) (k : ℕ) :
    (ball p k).card ≤ (2*Fintype.card I+1)^k := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    rw [ball,pow_succ]
    refine card_biUnion_le.trans (le_trans (sum_le_sum (fun z _ => neighbor_limit z)) ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ih

theorem in_ball (part : agrees P x p.1 p.2) (len : P.card ≤ width p+k) :
    record P x ∈ ball p k := by
  induction k generalizing P with
  | zero =>
    have eq : p.1 = P := eq_of_subset_of_card_le part.1 len
    have same : record P x = record p.1 p.2 := by
      subst P
      exact canonical _ _ (canonical_record _ _)
        (fun i hi => (part.2 i hi).symm.trans (agree_trim _ _ _ hi).symm)
    rw [ball,same]
    exact mem_singleton_self _
  | succ k ih =>
    rw [ball,mem_biUnion]
    by_cases close : P.card ≤ width p+k
    · exact ⟨_,ih part close,mem_insert_self _ _⟩
    have notSub : ¬ P ⊆ p.1 := by
      intro sub
      have : P.card ≤ width p := card_le_card sub
      omega
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr notSub
    obtain ⟨mem,out⟩ := mem_sdiff.mp hi
    have f : p.1 ⊆ P.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,part.1 hj⟩
    have shorter : (P.erase i).card ≤ width p+k := by
      rw [card_erase_of_mem mem];omega
    refine ⟨_,ih (P := P.erase i) ⟨f,part.2⟩ shorter,?_⟩
    exact mem_insert_of_mem (mem_image.mpr ⟨(i,x i),mem_univ _,extend_trim mem⟩)

def outgoing (a : ℕ) (f : Fn I) (p : Pattern I) :=
  univ.filter fun z => send a f p z ≠ 0

theorem fanout (deg : Low a f) (p : Pattern I) :
    (outgoing a f p).card ≤ (2*Fintype.card I+1)^9 := by
  refine le_trans (card_le_card ?_) (ball_limit p 9)
  intro z mem
  obtain ⟨_,_,le,can,eq⟩ := support deg (mem_filter.mp mem).2
  have e := canonical z z.2 can (fun _ _ => rfl)
  rw [e]
  exact in_ball eq le

theorem update_limit (deg : Low a f) (t : ℕ) :
    (∑ k ∈ range (t+1), ∑ p ∈ (plan deg).layer t k, (outgoing a f p).card) ≤
    (t+1)*(2*(a+3)^t)*(2*Fintype.card I+1)^9 := by
  calc
    _ ≤ ∑ _ ∈ range (t+1), 2*(a+3)^t*(2*Fintype.card I+1)^9 := by
      apply sum_le_sum
      intro k _
      refine le_trans (sum_le_sum (fun p _ => fanout deg p)) ?_
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (capacity deg t k)
    _ = _ := by simp only [sum_const,smul_eq_mul,card_range,mul_assoc]

end Direct.Primes.Flow
