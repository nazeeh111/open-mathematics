import StairNeed
import StairDisjoint
import StairAudit

/-! Exact number of records in the verifier's language on the
sharp grid frontier. This compares all accepted witnesses, even
those using more grids than the geometric minimum. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Finset Progression Fifteen

variable {d g q e m : ℕ}

def recordCount (d q e : ℕ) := if (q-e)%(d+1)=0 then 4 else 5

def Fewest (d g q e m : ℕ) : Prop :=
  (∃ R : Fin m → Run, (∀ i, Run.Bounded (width d g) (board d g) (R i)) ∧
    Sharp d g q e R ∧ (∑ i, (R i).times)=3*d+2) ∧
  (∀ z (R : Fin z → Run), Sharp d g q e R → m≤z)

theorem minimum_records (p : Parameters d g q e) (fit : e≤q) :
    Fewest d g q e (recordCount d q e) := by
  unfold recordCount
  split
  · rename_i h
    obtain ⟨n,equal⟩ := Nat.dvd_of_mod_eq_zero h
    have eq : q=e+(d+1)*n := by omega
    exact ⟨Series.four p eq,fun _ _ ok => at_least_four p ok⟩
  · rename_i h
    refine ⟨⟨steps d g q e,bounded p fit,accepted p fit,step_count _ _ _ _⟩,?_⟩
    intro z R ok
    apply le_of_not_gt
    intro bad
    obtain ⟨n,eq⟩ := ok.necessary p (by omega)
    exact h (Nat.mod_eq_zero_of_dvd ⟨n,by omega⟩)

theorem classification (p : Parameters d g q e) :
    ((∃ R : Fin 4 → Run, Sharp d g q e R) ↔ ∃ n, q=e+(d+1)*n) ∧
    ((∃ z, ∃ R : Fin z → Run, Sharp d g q e R) ↔ e≤q) := by
  refine ⟨⟨fun ⟨_,ok⟩ => ok.necessary p le_rfl,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨n,eq⟩
    obtain ⟨R,_,h,_⟩ := Series.four p eq
    exact ⟨R,h⟩
  · rintro ⟨_,_,h⟩
    exact p.limit (h.trace p)
  · intro fit
    exact ⟨5,_,accepted p fit⟩

theorem four_bits {W H a b k l : ℕ} {R : Fin 4 → Run} (h : ∀ i, (R i).Bounded W H) :
    (∑ i, (R i).bits)≤32*inputSize W H a b k l+60 := by
  have sum : (∑ i, (R i).bits)≤∑ _i : Fin 4, (1+3*(2*digits H+2)+4*(2*digits W+2)) :=
    sum_le_sum fun i _ => Run.bits_bound (h i)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at sum
  unfold inputSize
  omega

theorem fixed_gap (t : ℕ) (pos : 0<t) :
    let d := 2*t+1
    let g := t+1
    let W := width d g
    let H := board d g
    let a := short d g
    let b := long d g
    let k := horizontal d g t t
    let l := vertical d t t
    Fewest d g t t 4 ∧
    check W H a b k l (Four.four d g t)=true ∧
    (∑ i, (Four.four d g t i).bits)≤32*inputSize W H a b k l+60 ∧
    (∀ K, Sampled d g K l ↔ K≤k) ∧
    (∀ K, RealSplit W H a b K l ↔ K≤k) ∧
    (∀ K, Guillotine W H a b K l ↔ K+t≤k) ∧
    Minimum W H a b k l (3*d+2) ∧
    (∀ n, RealPacks W H a b n ↔ n≤k+l+1) := by
  have p : Parameters (2*t+1) (t+1) t t :=
    ⟨⟨by omega,by omega⟩,pos,by omega,by omega⟩
  exact ⟨⟨⟨_,Four.bounded p,Four.accepted p,Four.step_count _ _ _⟩,
    fun _ _ ok => at_least_four p ok⟩,Four.accepted p,four_bits (Four.bounded p),penalty t pos⟩

theorem record_examples :
    Fewest 3 2 1 1 4 ∧ Fewest 3 3 2 1 5 ∧ Fewest 3 6 5 1 4 ∧
    Fewest 5 3 2 2 4 ∧ Fewest 5 4 3 2 5 := by
  have x : Parameters 3 2 1 1 := ⟨⟨by decide,by decide⟩,by decide,by decide,by decide⟩
  have y : Parameters 3 3 2 1 := ⟨⟨by decide,by decide⟩,by decide,by decide,by decide⟩
  have z : Parameters 3 6 5 1 := ⟨⟨by decide,by decide⟩,by decide,by decide,by decide⟩
  have m : Parameters 5 3 2 2 := ⟨⟨by decide,by decide⟩,by decide,by decide,by decide⟩
  have n : Parameters 5 4 3 2 := ⟨⟨by decide,by decide⟩,by decide,by decide,by decide⟩
  exact ⟨minimum_records x (by decide),minimum_records y (by decide),
    minimum_records z (by decide),minimum_records m (by decide),minimum_records n (by decide)⟩

set_option maxHeartbeats 800000 in
theorem record_replay :
    check 30 26 5 7 9 12 (Four.four 3 2 1)=true ∧
    check 63 37 7 10 11 21 (steps 3 3 2 1)=true ∧
    check 234 70 13 19 17 48 (Series.grids 3 6 4 3 1)=true ∧
    check 195 93 13 16 26 60 (Four.four 5 3 2)=true ∧
    check 340 122 17 21 30 85 (steps 5 4 3 2)=true := by decide

#print axioms minimum_records
#print axioms classification
#print axioms fixed_gap
#print axioms record_examples
#print axioms record_replay
end PalletLoading.Support.Sampling.Profile.Runs
