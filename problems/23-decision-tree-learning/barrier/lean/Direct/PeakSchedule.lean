import Direct.PeakForecast

/-! Guard truncation, the checkpoint after overload, and the count of sparse forecasts. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

namespace Delay
variable {I : Type} [DecidableEq I] {H i j b n c : ℕ}

def trace (Q : ℕ → Finset I) (t : ℕ) := (range t).biUnion Q

theorem monotone_trace {Q : ℕ → Finset I} (h : i ≤ j) : trace Q i ⊆ trace Q j := by
  intro x hx
  obtain ⟨a,m,s⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨a,mem_range.mpr ((mem_range.mp m).trans_le h),s⟩

/-- Arbitrary cache reuse and pre-existing pins. Step indices start at zero
for the array of physical probes. -/
theorem increment {Q : ℕ → Finset I} (P : Finset I) (size : ∀ t, (Q t).card ≤ c)
    (h : i ≤ j) :
    (trace Q j \ P).card ≤ (trace Q i \ P).card + c*(j-i) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have sub : trace Q (j+1) \ P ⊆ (trace Q j \ P) ∪ Q j := by
      intro x hx
      obtain ⟨m,n⟩ := mem_sdiff.mp hx
      obtain ⟨a,v,t⟩ := mem_biUnion.mp m
      have := mem_range.mp v
      rcases lt_or_eq_of_le (show a ≤ j by omega) with lt|rfl
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,mem_range.mpr lt,t⟩,n⟩)
      exact mem_union_right _ t
    apply (card_le_card sub).trans
    rw [show j+1-i = j-i+1 by omega,Nat.mul_succ,← add_assoc]
    exact (card_union_le _ _).trans (Nat.add_le_add ih (size j))


def guard (Q : ℕ → Finset I) (H i : ℕ) := trace Q (i-1-H)

/-- Two roots can differ in the last H preceding directions. Guard
conditions at the earlier stage still form a prefix of the later ones. -/
theorem truncate {Q : (ℕ → Bool) → ℕ → Finset I} {x y : ℕ → Bool}
    (dependency : ∀ d, (∀ a, a ≤ d → x a = y a) → Q x d = Q y d)
    (matchPast : ∀ a, a+H < i → x a = y a) (time : i ≤ j) :
    guard (Q x) H i ⊆ guard (Q y) H j := by
  have e : guard (Q x) H i = guard (Q y) H i := by
    unfold guard trace
    apply biUnion_congr rfl
    intro d hd
    have hd' := mem_range.mp hd
    exact dependency d (fun a ha => matchPast _ (by omega))
  rw [e]
  exact monotone_trace (by omega)

/-- The earlier guard is padded outside the pins. A later certificate
cannot have higher remaining cost, regardless of its filler choices. -/
theorem padded (P G S T : Finset I) (prefixBits : G ⊆ T)
    (sameSize : S.card = T.card) (clean : S ∩ P ⊆ G) :
    (T \ P).card ≤ (S \ P).card := by
  have l : (S ∩ P).card ≤ (T ∩ P).card :=
    card_le_card (fun _ h => mem_inter.mpr ⟨prefixBits (clean h),(mem_inter.mp h).2⟩)
  have a := card_sdiff_add_card_inter S P
  have b := card_sdiff_add_card_inter T P
  omega

/-- The boundary exit e has not been reached when the cumulative
budget is exceeded at s. The selected checkpoint is inside the
search and has a descendant at distance H inside the search. -/
theorem emergency {Q : ℕ → Finset I} {w k s e : ℕ}
    (size : ∀ d, (Q d).card ≤ 2*w)
    (guardBound : (guard Q H i).card ≤ n)
    (overflow : n+k < (trace Q s).card)
    (slack : 6*w*H ≤ k) (pos : 0 < H) (first : 0 < i) (miss : s < e) :
    let t := 1+H*((s-1-H)/H)
    2*H+1 ≤ s ∧ i ≤ t ∧ t+H < e ∧ s < t+2*H := by
  have a : i-1-H ≤ s := by
    by_contra! bad
    have u : trace Q s ⊆ guard Q H i := monotone_trace bad.le
    have l := (card_le_card u).trans guardBound
    omega
  have b := increment (∅ : Finset I) size a
  simp only [sdiff_empty] at b
  unfold guard at guardBound
  have c : i+2*H ≤ s := by
    by_contra! bad
    have h := Nat.mul_le_mul_left (2*w) (show s-(i-1-H) ≤ 3*H by omega)
    have g : 2*w*(3*H) = 6*w*H := by ring
    omega
  have d := Nat.div_add_mod (s-1-H) H
  have f := Nat.mod_lt (s-1-H) pos
  dsimp only
  omega

/-- Early positions whose preceding H positions have not yet accumulated
enough forecasts. Each whole block discards at most t such forecasts. -/
def sparse (A : Finset ℕ) (H t : ℕ) :=
  A.filter fun j => H < j ∧ (A.filter fun i => i < j ∧ j ≤ i+H).card < t

theorem per_block {t : ℕ} (A : Finset ℕ) :
    ((sparse A H t).filter fun j => b*H < j ∧ j ≤ (b+1)*H).card ≤ t := by
  let S := (sparse A H t).filter fun j => b*H < j ∧ j ≤ (b+1)*H
  obtain e | ne := S.eq_empty_or_nonempty
  · change S.card ≤ t
    simp [e]
  let j := S.max' ne
  have m : j ∈ S := max'_mem _ ne
  obtain ⟨a,_,hj⟩ := mem_filter.mp m
  obtain ⟨_,_,low⟩ := mem_filter.mp a
  rw [Nat.succ_mul] at hj
  have sub : S.erase j ⊆ A.filter (fun i => i < j ∧ j ≤ i+H) := by
    intro i hi
    obtain ⟨d,v⟩ := mem_erase.mp hi
    have le : i ≤ j := le_max' S _ v
    obtain ⟨u,l,_⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨(mem_filter.mp u).1,by omega,by omega⟩
  have small := (card_le_card sub).trans_lt low
  rw [card_erase_of_mem m] at small
  change S.card ≤ t
  omega

theorem sparse_count {t : ℕ} (A : Finset ℕ)
    (pos : 0 < H) (start : ∀ i ∈ A, 0 < i) (stop : ∀ i ∈ A, i ≤ n*H) :
    (sparse A H t).card ≤ n*t := by
  let S := fun b => (sparse A H t).filter fun j => b*H < j ∧ j ≤ (b+1)*H
  have sub : sparse A H t ⊆ (range n).biUnion S := by
    intro x hx
    have h := (mem_filter.mp hx).1
    have p := start _ h
    have r := stop _ h
    let b := (x-1)/H
    have a : b*H ≤ x-1 := Nat.div_mul_le_self _ _
    have d := Nat.div_add_mod (x-1) H
    have m := Nat.mod_lt (x-1) pos
    have l : H*b = b*H := Nat.mul_comm _ _
    change H*b + _ = _ at d
    have bn : b < n := by
      by_contra! g
      have := Nat.mul_le_mul_right H g
      omega
    exact mem_biUnion.mpr ⟨b,mem_range.mpr bn,mem_filter.mpr
      ⟨hx,by omega,by rw [Nat.succ_mul]; omega⟩⟩
  have t' := sum_le_sum (s := range n) (fun b _ =>
    show (S b).card ≤ t from per_block A)
  exact (card_le_card sub).trans (card_biUnion_le.trans (by simpa using t'))

end Delay

end Direct.Peak
