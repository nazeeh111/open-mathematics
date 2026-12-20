import Direct.FirstOrder

/-! The unisolvence bound for samples containing at most m points per cell. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

variable {U : Type} [Fintype U] {n m d b : ℕ} {x : U → Point n}

abbrev Columns (n d m : ℕ) := Σ a : Fin m, ↥(slots n d a.val)

/-- The retained observations, viewed as a linear map over the
polynomial ring itself. No choice of a finite extension is required. -/
def data (x : U → Point n) (d m : ℕ) : (U → R) →ₗ[R] (Columns n d m → R) where
  toFun w z := mom x w z.1.val z.2.val
  map_add' v w := by
    funext z
    change mom x (v+w) _ _ = mom x v _ _ + mom x w _ _
    rw [mom,mom,mom,←sum_add_distrib]
    refine sum_congr rfl (fun u _ => ?_)
    by_cases z' : z.2.val ⊆ x u <;> simp [z',add_mul]
  map_smul' c w := by
    funext z
    change mom x (c • w) _ _ = c * mom x w _ _
    rw [mom,mom,mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    by_cases z' : z.2.val ⊆ x u <;> simp [z',mul_assoc]

theorem column_bound (distinct : Function.Injective x) (o : Order x d)
    (bound : m ≤ 2^n) (cap : ∀ i, (region o i).card ≤ m) :
    Fintype.card U ≤ Fintype.card (Columns n d m) := by
  have inj : Function.Injective (data x d m) := by
    intro v w eq
    apply sub_eq_zero.mp
    apply identify distinct o cap
    apply all_moments bound
    intro a ha P hp
    have z := congrFun (show data x d m (v-w) = 0 by rw [map_sub, eq, sub_self])
      ⟨⟨a,ha⟩,⟨P,hp⟩⟩
    exact z
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

def volume (n d : ℕ) := ∑ t ∈ range (d+1), n.choose t

/-- Count contributions at a single cap increment. -/
def inc (n d a : ℕ) :=
  if a = 0 then volume n d else (n-bits a).choose d

def limit (n d m : ℕ) := ∑ a ∈ range m, inc n d a

theorem tail_card (n b : ℕ) : (tailBits n b).card = n-b := by
  have h : (tailBits n b).card = (Ico b n).card := by
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact mem_Ico.mpr ⟨(mem_filter.mp hi).2,i.isLt⟩
    · intro a _ c _ he
      exact Fin.ext he
    · intro i hi
      obtain ⟨lo,up⟩ := mem_Ico.mp hi
      exact ⟨⟨i,up⟩,mem_filter.mpr ⟨mem_univ _,lo⟩,rfl⟩
  exact h.trans (Nat.card_Ico _ _)

theorem volume_count (V : Point n) (d : ℕ) :
    (V.powerset.filter (fun A => A.card ≤ d)).card = volume V.card d := by
  have e : V.powerset.filter (fun A => A.card ≤ d) =
      (range (d+1)).biUnion (fun k => powersetCard k V) := by
    ext A
    simp only [mem_filter,mem_powerset,mem_biUnion,mem_range,mem_powersetCard]
    exact ⟨fun ⟨u,l⟩ => ⟨_, Nat.lt_succ_of_le l,u,rfl⟩,
      fun ⟨k,l,u,eq⟩ => ⟨u,by omega⟩⟩
  rw [e, card_biUnion]
  · simp [volume,card_powersetCard]
  intro a _ b _ ne
  apply disjoint_left.mpr
  intro A ha hb
  exact ne ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)

theorem slot_count (n d a : ℕ) : (slots n d a).card = inc n d a := by
  unfold slots inc
  split
  · simpa using volume_count (univ : Point n) d
  · rw [card_powersetCard,tail_card]

theorem columns_count (n d m : ℕ) : Fintype.card (Columns n d m) = limit n d m := by
  simp only [Columns, Fintype.card_sigma, Fintype.card_coe, slot_count, limit]
  exact Fin.sum_univ_eq_sum_range (inc n d) m

theorem sparse (distinct : Function.Injective x) (o : Order x d)
    (bound : m ≤ 2^n) (cap : ∀ i, (region o i).card ≤ m) :
    Fintype.card U ≤ limit n d m := by
  rw [← columns_count]
  exact column_bound distinct o bound cap

end Direct.First
