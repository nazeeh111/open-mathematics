import SmallCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stable matchings and common round numbers

This file proves the equivalence in the complementary-rank case directly
for the complete preference model of SmallCases.lean. The two shores have
opposite chronological order. Cuts are represented by each man's last
selected round. Their sets of men shrink automatically.
-/
namespace IrvingLeather.CommonRounds

open StableMarriage Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 500000

variable {n : ℕ}

/-- Zero-based ranks in each pair are complementary. -/
def complementary (p : Profile n) : Prop :=
  ∀ m w, (p.manRank m w).val + (p.womanRank w m).val + 1 = n

variable (p : Profile n)

def atRound (t m : Fin n) : Fin n := (p.manRank m).symm t

@[simp] theorem rank_at (t m : Fin n) :
    p.manRank m (atRound p t m) = t := (p.manRank m).apply_symm_apply _

def levels (μ : Matching n) (m : Fin n) : Fin n := p.manRank m (μ m)

@[simp] theorem at_level (μ : Matching n) (m : Fin n) :
    atRound p (levels p μ m) m = μ m := (p.manRank m).symm_apply_apply _

variable (hc : complementary p)

include hc in
lemma round_inj (t : Fin n) : Function.Injective (atRound p t) := by
  intro i j e
  apply (p.womanRank (atRound p t j)).injective
  have hi := hc i (atRound p t i)
  have hj := hc j (atRound p t j)
  rw [rank_at,e] at hi
  rw [rank_at] at hj
  omega

def roundPerm (t : Fin n) : Matching n :=
  Equiv.ofBijective (atRound p t)
    (Finite.injective_iff_bijective.mp (round_inj p hc t))

@[simp] theorem round_apply (t m : Fin n) :
    roundPerm p hc t m = atRound p t m := rfl

/-- Every threshold is invariant under the relative permutation of
the adjacent rounds, equivalently it is a union of its cycles. -/
def closed (v : Fin n → Fin n) : Prop :=
  ∀ (a b : Fin n), a.val + 1 = b.val → ∀ w : Fin n,
    (b ≤ v ((roundPerm p hc a).symm w) ↔
     b ≤ v ((roundPerm p hc b).symm w))

lemma perm_iff (q : Matching n) (f : Fin n → Prop)
    (pres : ∀ i, f i → f (q i)) (i : Fin n) : f i ↔ f (q i) := by
  let g (j : Fin n) : ℕ := if f j then 1 else 0
  have le (j : Fin n) (_ : j ∈ univ) : g j ≤ g (q j) := by
    by_cases h : f j
    · simp [g,h,pres j h]
    · simp [g,h]
  have h := (sum_eq_sum_iff_of_le le).mp (Equiv.sum_comp q g).symm i (mem_univ _)
  refine ⟨pres i, fun a => ?_⟩
  apply Classical.byContradiction
  intro hn
  simp [g,hn,a] at h

variable (μ : Matching n)

include hc in
lemma moves_up (h : IsStable p μ) (t m : Fin n) (hm : t < levels p μ m) :
    t < levels p μ (μ.symm (atRound p t m)) := by
  let w := atRound p t m
  let j := μ.symm w
  have assign : μ j = w := μ.apply_symm_apply _
  have tr : p.manRank m w = t := rank_at p _ _
  have jr : p.manRank j w = levels p μ j := by unfold levels; rw [assign]
  have neq : μ m ≠ w := by
    intro eq
    unfold levels at hm
    rw [eq,tr] at hm
    exact lt_irrefl _ hm
  have le : t ≤ levels p μ j := by
    by_contra! lo
    have u := hc m w
    have v := hc j w
    rw [tr] at u
    rw [jr] at v
    have wom : p.womanRank w m < p.womanRank w j := by omega
    exact h m w ⟨neq, tr.symm ▸ hm, wom⟩
  have ne : t ≠ levels p μ j := by
    intro eq
    have e : atRound p t j = w := by rw [eq,at_level,assign]
    have hj : j = m := round_inj p hc t e
    rw [hj] at eq
    exact (ne_of_lt hm) eq
  exact lt_of_le_of_ne le ne

lemma stable_closed (h : IsStable p μ) : closed p hc (levels p μ) := by
  intro a b hab w
  let q (t : Fin n) := (roundPerm p hc t).trans μ.symm
  have same (t : Fin n) : q t ((roundPerm p hc t).symm w) = μ.symm w := by
    simp only [q,Equiv.trans_apply,Equiv.apply_symm_apply]
  have back (i : Fin n) (hi : b ≤ levels p μ i) :
      b ≤ levels p μ (q a i) := by
    change b ≤ levels p μ (μ.symm (atRound p a i))
    have gt := moves_up p hc μ h a i (by omega)
    omega
  have front (i : Fin n) (hi : b ≤ levels p μ i) :
      b ≤ levels p μ (q b i) := by
    change b ≤ levels p μ (μ.symm (atRound p b i))
    rcases eq_or_lt_of_le hi with e|e
    · rw [e,at_level,Equiv.symm_apply_apply]
    · exact (moves_up p hc μ h b i e).le
  have u := perm_iff (q a) (fun j => b ≤ levels p μ j) back ((roundPerm p hc a).symm w)
  have v := perm_iff (q b) (fun j => b ≤ levels p μ j) front ((roundPerm p hc b).symm w)
  rw [same] at u v
  exact u.trans v.symm

variable (v : Fin n → Fin n) (hv : closed p hc v)

-- A woman available up to a later threshold was strictly past every earlier one.
include hv in
lemma earlier (w : Fin n) (a b : Fin n) (hab : a < b)
    (hb : b ≤ v ((roundPerm p hc b).symm w)) :
    a < v ((roundPerm p hc a).symm w) := by
  obtain ⟨j,hj⟩ := b
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero _ hab)
  | succ j ih =>
    let u : Fin n := ⟨j, by omega⟩
    have he : u.val + 1 = (⟨j+1,hj⟩ : Fin n).val := rfl
    have hz := (hv _ _ he w).mpr hb
    have gu : u < v ((roundPerm p hc u).symm w) :=
      lt_of_lt_of_le (show u < (⟨j+1,hj⟩ : Fin n) from Nat.lt_succ_self j) hz
    have le : a ≤ u := Nat.le_of_lt_succ hab
    rcases eq_or_lt_of_le le with e|lt
    · rw [e]
      exact gu
    · exact ih u.isLt lt gu.le

def choose (m : Fin n) : Fin n := roundPerm p hc (v m) m

include hv in
lemma before (i j : Fin n) (hij : v i < v j) :
    choose p hc v i ≠ choose p hc v j := by
  intro h
  have hj : v j ≤ v ((roundPerm p hc (v j)).symm (choose p hc v j)) := by
    simp only [choose,Equiv.symm_apply_apply,le_refl]
  have z := earlier p hc v hv _ _ _ hij hj
  rw [← h] at z
  simp only [choose,Equiv.symm_apply_apply,lt_self_iff_false] at z

include hv in
theorem choose_inj : Function.Injective (choose p hc v) := by
  intro i j e
  rcases lt_trichotomy (v i) (v j) with h|h|h
  · exact False.elim (before p hc v hv i j h e)
  · unfold choose at e
    rw [h] at e
    exact (roundPerm p hc (v j)).injective e
  · exact False.elim (before p hc v hv j i h e.symm)

def assign : Matching n :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (choose_inj p hc v hv))

@[simp] theorem assign_apply (m : Fin n) :
    assign p hc v hv m = atRound p (v m) m := rfl

theorem assign_stable : IsStable p (assign p hc v hv) := by
  let q := assign p hc v hv
  intro i w hp
  let j := q.symm w
  let t := p.manRank i w
  have hjw : roundPerm p hc (v j) j = w := q.apply_symm_apply _
  have htw : roundPerm p hc t i = w := (p.manRank i).symm_apply_apply _
  have lt : t < v i := by
    have r := hp.2.1
    rw [assign_apply,rank_at] at r
    exact r
  have hle : t ≤ v j := by
    by_contra! l
    have hi : t ≤ v ((roundPerm p hc t).symm w) := by
      rw [← htw,Equiv.symm_apply_apply]
      exact lt.le
    have a := earlier p hc v hv w _ _ l hi
    rw [← hjw,Equiv.symm_apply_apply] at a
    exact lt_irrefl _ a
  have wi : (p.womanRank w i).val + t.val + 1 = n := by
    have H := hc i w
    unfold t
    omega
  have wj : (p.womanRank w j).val + (v j).val + 1 = n := by
    have H := hc j w
    have e : p.manRank j w = v j := by rw [← hjw,round_apply,rank_at]
    rw [e] at H
    omega
  have bad : p.womanRank w i < p.womanRank w j := hp.2.2
  omega

def cutEquiv : {μ : Matching n // IsStable p μ} ≃
    {v : Fin n → Fin n // closed p hc v} where
  toFun m := ⟨levels p m.val, stable_closed p hc m.val m.property⟩
  invFun a := ⟨assign p hc a.val a.property, assign_stable p hc a.val a.property⟩
  left_inv m := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp
  right_inv a := by
    apply Subtype.ext
    funext i
    simp [levels]

theorem common_count :
    numStableMatchings p = Fintype.card {v : Fin n → Fin n // closed p hc v} :=
  Fintype.card_congr (cutEquiv p hc)

#print axioms stable_closed
#print axioms choose_inj
#print axioms assign_stable
#print axioms cutEquiv
#print axioms common_count
end
end IrvingLeather.CommonRounds
