import Direct.PrimeDelta

/-! Isolation in a finite random coloring. All counts use the full
space of colorings, including when there is only one color. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes
open scoped Classical
noncomputable section
namespace Direct.Overlap

set_option maxHeartbeats 1600000

variable {U : Type} [Fintype U] {i j : U} {w : ℕ}

def solo (c : U → Fin w) (i : U) (R : Finset U) := ∀ k ∈ R, c k ≠ c i

theorem collisions (ne : j ≠ i) :
    (univ.filter fun c : U → Fin w => c j = c i).card * w ≤ Fintype.card (U → Fin w) := by
  let A := univ.filter fun c : U → Fin w => c j = c i
  let put : A × Fin w → U → Fin w := fun z => Function.update z.1.val j z.2
  have inj : Function.Injective put := by
    rintro ⟨⟨c,hc⟩,a⟩ ⟨⟨d,hd⟩,b⟩ eq
    change Function.update c j a = Function.update d j b at eq
    have same : ∀ k ≠ j, c k = d k := by
      intro k nk
      simpa [Function.update,nk] using congrFun eq k
    have tab : c = d := by
      funext k
      by_cases h : k = j
      · subst k
        exact (mem_filter.mp hc).2.trans ((same i ne.symm).trans (mem_filter.mp hd).2.symm)
      exact same k h
    have ab : a = b := by simpa using congrFun eq j
    subst d b
    rfl
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,A] using
    Fintype.card_le_of_injective put inj

theorem count_solo (i : U) (R : Finset U) (out : i ∉ R) (r : ℕ)
    (cap : r + R.card ≤ w) :
    r * Fintype.card (U → Fin w) ≤
      (univ.filter fun c : U → Fin w => solo c i R).card * w := by
  let failed := univ.filter fun c : U → Fin w => ¬solo c i R
  let bad (j : U) := univ.filter fun c : U → Fin w => c j = c i
  let N := Fintype.card (U → Fin w)
  have sub : failed ⊆ R.biUnion bad := by
    intro c hc
    have no := (mem_filter.mp hc).2
    unfold solo at no
    push_neg at no
    obtain ⟨k,hk,e⟩ := no
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have pay : failed.card * w ≤ R.card * N := by
    refine (Nat.mul_le_mul_right w ((card_le_card sub).trans card_biUnion_le)).trans ?_
    rw [Finset.sum_mul]
    have a : (∑ j ∈ R, (bad j).card*w) ≤ ∑ _j ∈ R, N := by
      refine sum_le_sum fun j hj => collisions ?_
      rintro rfl
      exact out hj
    simpa only [sum_const,nsmul_eq_mul] using a
  have split := filter_card_add_filter_neg_card_eq_card (s := univ)
    (fun c : U → Fin w => solo c i R)
  rw [card_univ] at split
  refine Nat.le_of_add_le_add_right (show _ + failed.card * w ≤ _ + failed.card * w from ?_)
  calc
    r * N + failed.card * w ≤ r * N + R.card * N := Nat.add_le_add_left pay _
    _ = (r + R.card) * N := by rw [add_mul]
    _ ≤ w * N := Nat.mul_le_mul_right _ cap
    _ = _ := by rw [← add_mul,show
      (univ.filter fun c : U → Fin w => solo c i R).card + failed.card = N from split,mul_comm]

variable {V : Type}

theorem sum_credits {A : Finset U} {E : U → Finset V} (gain : U → V → ℕ)
    (R : U → V → Finset U) (value : ℕ) (pos : 0 < w)
    (outside : ∀ i ∈ A, ∀ j ∈ E i, i ∉ R i j)
    (size : ∀ i ∈ A, ∀ j ∈ E i, gain i j + (R i j).card ≤ w)
    (point : ∀ c : U → Fin w,
      (∑ i ∈ A, ((E i).filter fun j => solo c i (R i j)).card) ≤ value) :
    (∑ i ∈ A, ∑ j ∈ E i, gain i j) ≤ value * w := by
  let N := Fintype.card (U → Fin w)
  have npos : 0 < N := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,pos⟩⟩
  let fee (c : U → Fin w) (i : U) (j : V) := if solo c i (R i j) then 1 else (0 : ℕ)
  have each : ∀ i ∈ A, ∀ j ∈ E i,
      gain i j * N ≤ (∑ c : U → Fin w, fee c i j) * w := by
    intro i hi j hj
    have h := count_solo i (R i j) (outside i hi j hj) _ (size i hi j hj)
    simpa only [fee,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using h
  have per : ∀ c : U → Fin w, (∑ i ∈ A, ∑ j ∈ E i, fee c i j) ≤ value := by
    intro c
    simpa only [fee,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using point c
  have total : (∑ i ∈ A, ∑ j ∈ E i, ∑ c : U → Fin w, fee c i j) ≤ value*N := by
    calc
      _ = ∑ i ∈ A, ∑ c : U → Fin w, ∑ j ∈ E i, fee c i j := by
        exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ c : U → Fin w, ∑ i ∈ A, ∑ j ∈ E i, fee c i j := sum_comm
      _ ≤ ∑ _c : U → Fin w, value := sum_le_sum fun c _ => per c
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,N]; rw [mul_comm]
  apply Nat.le_of_mul_le_mul_right _ npos
  calc
    _ ≤ (∑ i ∈ A, ∑ j ∈ E i, ∑ c : U → Fin w, fee c i j) * w := by
      simp only [Finset.sum_mul]
      exact sum_le_sum fun i hi => sum_le_sum fun j hj => by
        simpa only [Finset.sum_mul] using each i hi j hj
    _ ≤ value*N*w := Nat.mul_le_mul_right _ total
    _ = _ := by rw [mul_right_comm]

end Direct.Overlap
