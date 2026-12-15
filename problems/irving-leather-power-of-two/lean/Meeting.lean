import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Lattice.Union

/-!
# First entry of a partner's label

Each transition of a permutation sequence is treated as one event. The
support of a current couple is the union of the labels in its causal past,
including the starting labels of that couple. At a meeting, count the
distinct earlier partners each person had before the other's label entered
the support. The sum is at most the support size. This version even allows
returns, in which case it counts distinct partners, not changes.
-/

namespace IrvingLeather.Meeting
open Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 600000

variable {n : ℕ} (π : ℕ → Equiv.Perm (Fin n))

def movers (t : ℕ) : Finset (Fin n) :=
  univ.filter (fun x => π (t+1) x ≠ π t x)

def past : ℕ → Fin n → Finset (Fin n)
  | 0, x => {x}
  | t+1, x => if x ∈ movers π t then
      (movers π t).biUnion (past t) else past t x

lemma on_man (x : Fin n) {s t : ℕ} (h : s ≤ t) : past π s x ⊆ past π t x := by
  induction h with
  | refl => exact Subset.rfl
  | @step t _ ih =>
    refine ih.trans ?_
    rw [past]
    split
    · rename_i h
      exact fun _ hy => mem_biUnion.mpr ⟨x,h,hy⟩
    · exact Subset.rfl

/-- At the next instant, opposite ends of an old partnership have the
same support, whether or not they moved. -/
lemma after (t : ℕ) (x : Fin n) :
    past π (t+1) ((π (t+1)).symm (π t x)) = past π (t+1) x := by
  by_cases e : π (t+1) x = π t x
  · rw [← e, Equiv.symm_apply_apply]
  have hx : x ∈ movers π t := mem_filter.mpr ⟨mem_univ _, e⟩
  have hy : (π (t+1)).symm (π t x) ∈ movers π t := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Equiv.apply_symm_apply]
    intro he
    have f := (π t).injective he
    exact e ((congrArg (π (t+1)) f).trans (Equiv.apply_symm_apply _ _))
  rw [past, if_pos hy, past, if_pos hx]

lemma on_woman (y : Fin n) {s t : ℕ} (h : s ≤ t) :
    past π s ((π s).symm y) ⊆ past π t ((π t).symm y) := by
  induction h with
  | refl => exact Subset.rfl
  | @step t _ ih =>
    have next := after π t ((π t).symm y)
    rw [Equiv.apply_symm_apply] at next
    rw [next]
    exact ih.trans (on_man π _ t.le_succ)

lemma man_mem (t : ℕ) (x : Fin n) : x ∈ past π t x :=
  on_man π x (Nat.zero_le t) (by simp [past])

lemma partner_mem (init : π 0 = Equiv.refl (Fin n)) (t : ℕ) (x : Fin n) :
    π t x ∈ past π t x := by
  have h := on_woman π (π t x) (Nat.zero_le t)
  rw [Equiv.symm_apply_apply, init] at h
  exact h (by simp [past])

def womenBefore (t : ℕ) (a b : Fin n) : Finset (Fin n) :=
  univ.filter fun y => ∃ i ≤ t, π i a = y ∧ b ∉ past π i a

def menBefore (t : ℕ) (a b : Fin n) : Finset (Fin n) :=
  univ.filter fun x => ∃ i ≤ t, π i x = b ∧ a ∉ past π i x

section Cut

variable (t : ℕ) (a b : Fin n)

/-- Run just the past events in whose support at least one label is missing. -/
def allowed (T : Finset (Fin n)) : Prop :=
  T ⊆ past π t a ∧ (a ∉ T ∨ b ∉ T)

def last (x : Fin n) : ℕ :=
  Nat.findGreatest (fun i => allowed π t a b (past π i x)) t

def partner (x : Fin n) := π (last π t a b x) x

lemma prior {x : Fin n} {i : ℕ} (hi : i ≤ t) (h : allowed π t a b (past π i x)) :
    i ≤ last π t a b x := Nat.le_findGreatest hi h

lemma prior_other {y : Fin n} {i : ℕ} (hi : i ≤ t) (h : allowed π t a b (past π i y))
    {x : Fin n} (hp : π i y = partner π t a b x) : i ≤ last π t a b x := by
  let l := last π t a b x
  by_contra! hl
  have hli : l + 1 ≤ i := hl
  have hs := on_woman π (π i y) hli
  rw [Equiv.symm_apply_apply, hp] at hs
  change past π (l+1) ((π (l+1)).symm (π l x)) ⊆ _ at hs
  rw [after] at hs
  have ha : allowed π t a b (past π (l+1) x) := by
    refine ⟨hs.trans h.1, ?_⟩
    exact h.2.imp (fun ha hz => ha (hs hz)) (fun hb hz => hb (hs hz))
  exact (Nat.not_succ_le_self l) (prior π t a b (hli.trans hi) ha)

lemma last_ok (met : π t a = b) {x : Fin n} (hx : x ∈ menBefore π t a b) :
    allowed π t a b (past π (last π t a b x) x) := by
  obtain ⟨i, hi, hxb, hax⟩ := (mem_filter.mp hx).2
  have hs := on_woman π b hi
  rw [show (π i).symm b = x by rw [← hxb, Equiv.symm_apply_apply],
      show (π t).symm b = a by rw [← met, Equiv.symm_apply_apply]] at hs
  exact Nat.findGreatest_spec (P := fun k => allowed π t a b (past π k x)) hi ⟨hs,Or.inl hax⟩

lemma last_le (x : Fin n) : last π t a b x ≤ t := Nat.findGreatest_le _

lemma pairing (met : π t a = b) :
    Set.InjOn (partner π t a b) (menBefore π t a b : Set (Fin n)) := by
  intro x hx y hy h
  have xy := prior_other π t a b (last_le π t a b x) (last_ok π t a b met hx) h
  have yx := prior_other π t a b (last_le π t a b y) (last_ok π t a b met hy) h.symm
  unfold partner at h
  rw [le_antisymm xy yx] at h
  exact (π _).injective h

/-- The two counts before the partner labels enter the respective
causal pasts sum to at most the size of the support at the meeting. -/
theorem meeting_time (init : π 0 = Equiv.refl (Fin n)) (met : π t a = b) :
    (womenBefore π t a b).card + (menBefore π t a b).card ≤ (past π t a).card := by
  let W := womenBefore π t a b
  let M := menBefore π t a b
  let f := partner π t a b
  have hd : Disjoint W (M.image f) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨i, hi, hay, hbi⟩ := (mem_filter.mp hy).2
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    obtain ⟨j, hj, hxb, hja⟩ := (mem_filter.mp hx).2
    have h₁ := prior_other π t a b hi (x := x)
      ⟨on_man π a hi,Or.inr hbi⟩ hay
    have hs := on_woman π b hj
    rw [show (π j).symm b = x by rw [← hxb, Equiv.symm_apply_apply],
        show (π t).symm b = a by rw [← met, Equiv.symm_apply_apply]] at hs
    have h₂ := prior π t a b hj (x := x) ⟨hs,Or.inl hja⟩
    have hg := (last_ok π t a b met hx).2
    rcases hg with ha | hb
    · have hw := on_woman π (π i a) h₁
      rw [Equiv.symm_apply_apply, hay] at hw
      change past π i a ⊆ past π _ ((π _).symm (π _ x)) at hw
      rw [Equiv.symm_apply_apply] at hw
      exact ha (hw (man_mem π _ _))
    · exact hb (on_man π x h₂ (hxb ▸ partner_mem π init j x))
  have sub : W ∪ M.image f ⊆ past π t a := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨i,hi,h,_⟩ := (mem_filter.mp hy).2
      exact on_man π a hi (h ▸ partner_mem π init i a)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (last_ok π t a b met hx).1 (partner_mem π init _ x)
  have c := card_le_card sub
  rw [card_union_of_disjoint hd, card_image_of_injOn (pairing π t a b met)] at c
  exact c

#print axioms after
#print axioms on_woman
#print axioms pairing
#print axioms meeting_time
end Cut
end
end IrvingLeather.Meeting
