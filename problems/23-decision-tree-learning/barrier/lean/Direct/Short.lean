import Direct.Rankings
import Direct.RawSignals

/-!
Iterate the integer potential and bound every logical certificate.
Ranks in this file start at zero. The opposing prefix includes the
entry at the indicated rank.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Rankings
open Slots

set_option maxHeartbeats 2400000

theorem combine {x y s t : ℕ} (a : x ≤ s) (b : y ≤ t) :
    price s x * price t y = price (s+t) (x+y) := by
  unfold price
  rw [show s+t-(x+y) = (s-x)+(t-y) by omega,pow_add,pow_add]
  ac_rfl

theorem length_bound {q N r : ℕ} (hr : r ≤ N)
    (small : price N r ≤ 2^(N+2*q)) : r ≤ 4*q := by
  have aux : 3^r ≤ 2^(r+2*q) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := N-r))
    rw [← pow_add,show r+2*q+(N-r) = N+2*q by omega]
    exact small
  have exp : (2:ℕ)^(3*r) ≤ 2^((r+2*q)*2) := by
    calc
      _ = 8^r := by rw [pow_mul,show (2:ℕ)^3 = 8 by decide]
      _ ≤ (3^2)^r := Nat.pow_le_pow_left (by decide) r
      _ = (3^r)^2 := pow_right_comm _ _ _
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left aux 2
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp exp
  omega

variable {m : ℕ}
abbrev Family (m : ℕ) := Finset (Finset (Side m))

def halves (m : ℕ) : Family m := (univ : Finset (Side m)).powersetCard m

theorem halves_size (m : ℕ) : (halves m).card ≤ 2^(m+m) := by
  have sub : halves m ⊆ (univ : Finset (Side m)).powerset := by
    intro a _
    exact mem_powerset.mpr (subset_univ _)
  simpa [Side,card_powerset] using card_le_card sub

theorem many (pos : 0 < m) (J : Finset (Side m)) :
    ∃ (p : Side m → Side m ≃ Side m) (t : Side m → Finset (Side m) → ℕ),
      (∀ i ∈ J, ∀ S ∈ halves m, ∃ x ∈ S, (p i x).val = t i S) ∧
      (∀ S ∈ halves m, (∑ i ∈ J, t i S) ≤ J.card*(m+m)) ∧
      (∑ S ∈ halves m, price (J.card*(m+m)) (∑ i ∈ J, t i S)) ≤
        2^(J.card*(m+m)+(m+m)+J.card) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Equiv.refl _,fun _ _ => 0,by simp,by simp,?_⟩
    simpa [price] using halves_size m
  | @insert j J hj ih =>
    obtain ⟨p,t,hit,size,bound⟩ := ih
    let w := fun S => price (J.card*(m+m)) (∑ i ∈ J, t i S)
    obtain ⟨f,l,found,scale⟩ := permutation m pos (halves m) w
      (fun _ h => (mem_powersetCard.mp h).2)
    let p' := fun i => if i = j then f else p i
    let t' := fun i => if i = j then l else t i
    have fresh : ∀ S ∈ halves m, l S ≤ m+m := by
      intro S hs
      obtain ⟨x,_,eq⟩ := found S hs
      exact eq ▸ (f x).isLt.le
    have total (S) : (∑ i ∈ insert j J, t' i S) = (∑ i ∈ J, t i S) + l S := by
      rw [sum_insert hj,add_comm]
      congr 1
      · apply sum_congr rfl
        intro i hi
        have ne : i ≠ j := fun h => hj (h ▸ hi)
        simp [t',ne]
      simp [t']
    refine ⟨p',t',?_,?_,?_⟩
    · intro i hi S hS
      by_cases eq : i = j
      · simpa [p',t',eq] using found S hS
      have mem := (mem_insert.mp hi).resolve_left eq
      simpa [p',t',eq] using hit i mem S hS
    · intro S hS
      rw [total,card_insert_of_not_mem hj,Nat.succ_mul]
      exact Nat.add_le_add (size S hS) (fresh S hS)
    rw [card_insert_of_not_mem hj, Nat.succ_mul]
    calc
      _ = ∑ S ∈ halves m, w S * price (m+m) (l S) := by
        apply sum_congr rfl
        intro S hS
        rw [total]
        exact (combine (size S hS) (fresh S hS)).symm
      _ ≤ _ := scale.trans ((Nat.mul_le_mul_left _ bound).trans_eq (by
        rw [show (2:ℕ)*2^(m+m) = 2^(m+m+1) by rw [pow_succ,mul_comm],← pow_add]
        congr 1
        omega))

theorem short (pos : 0 < m) :
    ∃ r : Rank m, ∀ a : Term m, (watch r a).card ≤ 6*(m+m) := by
  obtain ⟨p,t,hit,size,bound⟩ := many pos univ
  let r : Rank m := fun _ j => p j
  refine ⟨r,fun a => ?_⟩
  have mem : a.half ∈ halves m := mem_powersetCard.mpr ⟨subset_univ _,a.size⟩
  have moment :=
    (single_le_sum (f := fun S => price ((univ : Finset (Side m)).card*(m+m)) (∑ i, t i S))
      (fun _ _ => Nat.zero_le _) mem).trans bound
  have cap := size a.half mem
  simp only [card_univ,Fintype.card_fin] at cap moment
  rw [show (m+m)*(m+m)+(m+m)+(m+m) = (m+m)*(m+m)+2*(m+m) by ring] at moment
  have low := length_bound cap moment
  let row := fun i : Side m => univ.filter fun x : Side m => (i,x) ∈ watch r a
  have count : ∑ i, (row i).card = (watch r a).card := by
    have sum : (univ.filter fun z : Pos m => z ∈ watch r a).card = (watch r a).card := by simp
    rw [card_filter,Fintype.sum_prod_type] at sum
    simpa only [row,card_filter] using sum
  have each : ∀ i : Side m,
      (row i).card ≤ (if i = a.bucket then m+m else 0) + (t i a.half + 1) := by
    intro i
    by_cases same : i = a.bucket
    · rw [if_pos same]
      have h := card_le_univ (row i)
      simp only [Fintype.card_fin] at h
      omega
    obtain ⟨x,hx,eq⟩ := hit i (mem_univ i) _ mem
    let map := fun y : Side m => (p a.bucket y).val
    have inj : Function.Injective map := fun _ _ e => (p a.bucket).injective (Fin.ext e)
    have sub : (row i).image map ⊆ range (t i a.half+1) := by
      intro j hj
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      have ok := ((mem_filter.mp (mem_filter.mp hy).2).2).resolve_left same
      apply mem_range.mpr
      rw [←eq]
      exact Nat.lt_succ_of_le (ok x hx)
    have h := card_le_card sub
    rw [card_image_of_injective _ inj,card_range] at h
    simpa [same] using h
  have result := sum_le_sum (s := univ) (fun i _ => each i)
  rw [count, sum_add_distrib,sum_add_distrib] at result
  simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,mul_one] at result
  omega

end Direct.Rankings
