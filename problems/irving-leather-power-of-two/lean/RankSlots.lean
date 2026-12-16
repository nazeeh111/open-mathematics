import SmallCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# From stable families to histories

The event labels are nontrivial upper cuts in a man's list, taken as
sets of stable matchings. Each exchange has well-defined incoming and
outgoing partnerships in both the row and column descriptions. The injection
does not need the theorem that an individual rotation is a cycle.

The profile and stability predicate come from SmallCases.lean.
-/

namespace IrvingLeather.RankHistory
open StableMarriage Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 1500000

variable {n : ℕ} (p : Profile n)
abbrev Family (n : ℕ) := Finset (Matching n)

def stable : Family n := univ.filter (IsStable p)

@[simp] theorem mem_stable (μ : Matching n) : μ ∈ stable p ↔ IsStable p μ := by
  simp [stable]

/-- Across two stable matchings a woman leaves her old partner for
a better one exactly when he changes for the worse. -/
theorem polar {μ ν : Matching n} (hm : IsStable p μ) (hn : IsStable p ν) (i : Fin n) :
    p.manRank i (μ i) < p.manRank i (ν i) ↔
    p.womanRank (μ i) (ν.symm (μ i)) < p.womanRank (μ i) i := by
  let π := μ.trans ν.symm
  let A := fun i => p.manRank i (μ i) < p.manRank i (ν i)
  let B := fun i => p.womanRank (μ i) (π i) < p.womanRank (μ i) i
  have back (i : Fin n) : ν (π i) = μ i := by simp [π]
  have ab (i) (h : A i) : B i := by
    have neq : ν i ≠ μ i := by
      intro he
      exact (show p.manRank i (μ i) ≠ p.manRank i (ν i) from h.ne) (congrArg _ he.symm)
    have neq' : π i ≠ i := fun he => neq ((congrArg ν he.symm).trans (back i))
    apply lt_of_not_ge
    intro he
    exact hn i (μ i) ⟨neq, h, lt_of_le_of_ne he
      (fun heq => neq' ((p.womanRank (μ i)).injective heq.symm))⟩
  have ba (i) (h : B i) : A (π i) := by
    have ne : π i ≠ i := fun h' => h.ne (congrArg _ h')
    have ne' := μ.injective.ne ne
    have hw : p.womanRank (μ i) (π i) < p.womanRank (μ i) (μ.symm (μ i)) := by
      simpa only [Equiv.symm_apply_apply] using h
    change p.manRank (π i) (μ (π i)) < p.manRank (π i) (ν (π i))
    rw [back i]
    apply lt_of_not_ge
    intro he
    exact hm (π i) (μ i) ⟨ne', lt_of_le_of_ne he
      (fun heq => ne' ((p.manRank (π i)).injective heq.symm)), hw⟩
  let f := fun i => if A i then 1 else (0 : ℕ)
  have moves (j : Fin n) (_ : j ∈ (univ : Finset (Fin n))) : f j ≤ f (π j) := by
    by_cases h : A j
    · simp [f, h, ba j (ab j h)]
    · simp [f, h]
  have eq : f i = f (π i) := (sum_eq_sum_iff_of_le moves).mp
    (π.sum_comp f).symm i (mem_univ i)
  refine ⟨ab i, fun h => ?_⟩
  change A i
  by_contra no
  simp [f, no, ba i h] at eq

section Threshold
variable {α : Type*} (F : Finset α) (s : α → ℕ)

/-- The set at the beginning and at the end of a slot. -/
def enter (a : α) := F.filter fun b => s a ≤ s b
def leave (a : α) := F.filter fun b => s a < s b

def cuts : Finset (Finset α) := (F.image (enter F s)).erase F

theorem in_enter (a b : α) : b ∈ enter F s a ↔ b ∈ F ∧ s a ≤ s b :=
  mem_filter
theorem in_leave (a b : α) : b ∈ leave F s a ↔ b ∈ F ∧ s a < s b :=
  mem_filter

theorem cut_iff (C : Finset α) :
    C ∈ cuts F s ↔ C ≠ F ∧ ∃ a ∈ F, enter F s a = C := by
  simp only [cuts, mem_erase, mem_image]

theorem cut_exit (C : Finset α) :
    C ∈ cuts F s ↔ C.Nonempty ∧ ∃ a ∈ F, leave F s a = C := by
  rw [cut_iff]
  constructor
  · rintro ⟨ne, b, hb, rfl⟩
    refine ⟨⟨b, (in_enter _ _ _ _).mpr ⟨hb, le_rfl⟩⟩, ?_⟩
    have below : (F.filter fun a => s a < s b).Nonempty := by
      by_contra no
      apply ne
      ext a
      rw [in_enter]
      exact ⟨And.left, fun ha => ⟨ha, le_of_not_gt fun h => no ⟨a, mem_filter.mpr ⟨ha,h⟩⟩⟩⟩
    obtain ⟨a, ha, high⟩ := exists_max_image _ s below
    obtain ⟨haF, hab⟩ := mem_filter.mp ha
    refine ⟨a, haF, ?_⟩
    ext c
    rw [in_leave, in_enter]
    exact ⟨fun ⟨hc,lt⟩ => ⟨hc, le_of_not_gt fun h =>
      (not_le_of_gt lt) (high c (mem_filter.mpr ⟨hc,h⟩))⟩,
      fun ⟨hc,le⟩ => ⟨hc, hab.trans_le le⟩⟩
  · rintro ⟨ne, a, ha, rfl⟩
    have proper : leave F s a ≠ F := by
      intro he
      have h := (in_leave F s a a).mp (he.symm ▸ ha)
      exact lt_irrefl _ h.2
    obtain ⟨b, hb, low⟩ := exists_min_image _ s ne
    obtain ⟨hbF, hab⟩ := (in_leave _ _ _ _).mp hb
    refine ⟨proper, b, hbF, ?_⟩
    ext c
    rw [in_enter, in_leave]
    exact ⟨fun ⟨hc,le⟩ => ⟨hc,hab.trans_le le⟩,
      fun ⟨hc,lt⟩ => ⟨hc, low c ((in_leave F s _ _).mpr ⟨hc,lt⟩)⟩⟩

theorem enter_value {a b : α} (ha : a ∈ F) (hb : b ∈ F)
    (eq : enter F s a = enter F s b) : s a = s b := by
  have h₁ : b ∈ enter F s a := eq.symm ▸ (in_enter F s b b).mpr ⟨hb, le_rfl⟩
  have h₂ : a ∈ enter F s b := eq ▸ (in_enter F s a a).mpr ⟨ha, le_rfl⟩
  exact le_antisymm ((in_enter _ _ _ _).mp h₁).2 ((in_enter _ _ _ _).mp h₂).2

theorem leave_value {a b : α} (ha : a ∈ F) (hb : b ∈ F)
    (eq : leave F s a = leave F s b) : s a = s b := by
  apply le_antisymm <;> apply le_of_not_gt
  · intro h
    have hb' : a ∈ leave F s b := (in_leave _ _ _ _).mpr ⟨ha,h⟩
    rw [← eq] at hb'
    exact lt_irrefl _ ((in_leave _ _ _ _).mp hb').2
  · intro h
    have ha' : b ∈ leave F s a := (in_leave _ _ _ _).mpr ⟨hb,h⟩
    rw [eq] at ha'
    exact lt_irrefl _ ((in_leave _ _ _ _).mp ha').2

theorem comparable {C D : Finset α} (hc : C ∈ cuts F s) (hd : D ∈ cuts F s) :
    C ⊆ D ∨ D ⊆ C := by
  obtain ⟨_, a, _, rfl⟩ := (cut_iff _ _ _).mp hc
  obtain ⟨_, b, _, rfl⟩ := (cut_iff _ _ _).mp hd
  rcases le_total (s a) (s b) with le | le
  · right
    intro i hi
    obtain ⟨h,l⟩ := (in_enter _ _ _ _).mp hi
    exact (in_enter _ _ _ _).mpr ⟨h,le.trans l⟩
  · left
    intro i hi
    obtain ⟨h,l⟩ := (in_enter _ _ _ _).mp hi
    exact (in_enter _ _ _ _).mpr ⟨h,le.trans l⟩

end Threshold

/-- Men's ranks go up and the reverse ranks of women go up. -/
def row (i : Fin n) (μ : Matching n) : ℕ := (p.manRank i (μ i)).val
def col (w : Fin n) (μ : Matching n) : ℕ := n - 1 - (p.womanRank w (μ.symm w)).val

lemma same_slot {μ : Matching n} (hm : μ ∈ stable p) (i : Fin n) :
    enter (stable p) (row p i) μ = enter (stable p) (col p (μ i)) μ ∧
    leave (stable p) (row p i) μ = leave (stable p) (col p (μ i)) μ := by
  have test (ν : Matching n) (hn : ν ∈ stable p) :
      row p i μ < row p i ν ↔ col p (μ i) μ < col p (μ i) ν := by
    have eq := polar p ((mem_stable _ _).mp hm) ((mem_stable _ _).mp hn) i
    simp only [row, col, Equiv.symm_apply_apply]
    omega
  constructor
  · ext ν
    rw [in_enter, in_enter]
    by_cases hn : ν ∈ stable p
    · have eq := test ν hn
      have eq' : row p i μ = row p i ν ↔ col p (μ i) μ = col p (μ i) ν := by
        simp only [row, col, Equiv.symm_apply_apply]
        constructor
        · intro same
          have partners := (p.manRank i).injective (Fin.val_injective same)
          rw [partners, Equiv.symm_apply_apply]
        · intro same
          have partners : p.womanRank (μ i) i = p.womanRank (μ i) (ν.symm (μ i)) := by omega
          have h := (p.womanRank (μ i)).injective partners
          have back : ν i = μ i := (congrArg ν h).trans (Equiv.apply_symm_apply _ _)
          rw [back]
      simp only [hn, true_and, le_iff_lt_or_eq, eq, eq']
    · simp [hn]
  · ext ν
    rw [in_leave, in_leave]
    by_cases hn : ν ∈ stable p
    · simp [hn, test ν hn]
    · simp [hn]

def events := univ.biUnion (fun i => cuts (stable p) (row p i))
def actors (C : Family n) := univ.filter fun i => C ∈ cuts (stable p) (row p i)
def arrives (C : Family n) (i w : Fin n) : Prop :=
  ∃ μ ∈ stable p, μ i = w ∧ enter (stable p) (row p i) μ = C
def departs (C : Family n) (i w : Fin n) : Prop :=
  ∃ μ ∈ stable p, μ i = w ∧ leave (stable p) (row p i) μ = C

theorem event_exists (C : Family n) :
    C ∈ events p ↔ ∃ i, i ∈ actors p C := by
  simp [events, actors]

lemma proper {C : Family n} (hc : C ∈ events p) :
    C.Nonempty ∧ C ≠ stable p := by
  obtain ⟨i, hi⟩ := (event_exists _ _).mp hc
  have hi' := (mem_filter.mp hi).2
  exact ⟨((cut_exit _ _ _).mp hi').1, ((cut_iff _ _ _).mp hi').1⟩

theorem outgoing {C : Family n} (hc : C ∈ events p) (i : Fin n) :
    i ∈ actors p C ↔ ∃ w, departs p C i w := by
  simp only [actors, mem_filter, mem_univ, true_and, cut_exit, (proper p hc).1, departs]
  exact ⟨fun ⟨μ, h, e⟩ => ⟨μ i, μ, h, rfl, e⟩, fun ⟨_, μ, h, _, e⟩ => ⟨μ,h,e⟩⟩

theorem incoming {C : Family n} (hc : C ∈ events p) (i : Fin n) :
    i ∈ actors p C ↔ ∃ w, arrives p C i w := by
  simp only [actors, mem_filter, mem_univ, true_and, cut_iff, arrives]
  rw [and_iff_right (proper p hc).2]
  exact ⟨fun ⟨μ, h, e⟩ => ⟨μ i, μ, h, rfl, e⟩, fun ⟨_, μ, h, _, e⟩ => ⟨μ,h,e⟩⟩

theorem balance {C : Family n} (hc : C ∈ events p) (w : Fin n) :
    (∃ i, departs p C i w) ↔ ∃ i, arrives p C i w := by
  have h : (∃ μ ∈ stable p, leave (stable p) (col p w) μ = C) ↔
      ∃ μ ∈ stable p, enter (stable p) (col p w) μ = C := by
    have e := (cut_exit (stable p) (col p w) C).symm.trans (cut_iff _ _ _)
    rw [and_iff_right (proper p hc).1, and_iff_right (proper p hc).2] at e
    exact e
  constructor
  · rintro ⟨i, μ, hm, rfl, leave_eq⟩
    obtain ⟨ν, hn, enter_eq⟩ := h.mp ⟨μ, hm, (same_slot p hm i).2.symm.trans leave_eq⟩
    refine ⟨ν.symm (μ i), ν, hn, Equiv.apply_symm_apply _ _, ?_⟩
    rw [(same_slot p hn _).1, Equiv.apply_symm_apply, enter_eq]
  · rintro ⟨i, μ, hm, rfl, enter_eq⟩
    obtain ⟨ν, hn, leave_eq⟩ := h.mpr ⟨μ, hm, (same_slot p hm i).1.symm.trans enter_eq⟩
    refine ⟨ν.symm (μ i), ν, hn, Equiv.apply_symm_apply _ _, ?_⟩
    rw [(same_slot p hn _).2, Equiv.apply_symm_apply, leave_eq]

theorem different {C : Family n} {i w : Fin n}
    (old : departs p C i w) (new : arrives p C i w) : False := by
  obtain ⟨μ,hm,rfl,he⟩ := old
  obtain ⟨ν,hn,hv,hf⟩ := new
  have mem : ν ∈ enter (stable p) (row p i) ν := (in_enter _ _ _ _).mpr ⟨hn, le_rfl⟩
  rw [hf, ← he] at mem
  have heq : row p i μ = row p i ν := by simp [row, hv]
  exact heq.not_lt ((in_leave _ _ _ _).mp mem).2

theorem event_size {C : Family n} (hc : C ∈ events p) : 2 ≤ (actors p C).card := by
  obtain ⟨i,hi⟩ := (event_exists _ _).mp hc
  obtain ⟨w, hw⟩ := (outgoing _ hc i).mp hi
  obtain ⟨j, hj⟩ := (balance _ hc w).mp ⟨i,hw⟩
  refine one_lt_card.mpr ⟨i,hi,j,(incoming _ hc j).mpr ⟨w,hj⟩,?_⟩
  rintro rfl
  exact different p hw hj

theorem row_unique {C : Family n} {i w v : Fin n} :
    (departs p C i w → departs p C i v → w = v) ∧
    (arrives p C i w → arrives p C i v → w = v) := by
  constructor
  · rintro ⟨μ, hm, rfl, h₁⟩ ⟨ν, hn, rfl, h₂⟩
    exact (p.manRank i).injective (Fin.val_injective
      (leave_value (stable p) (row p i) hm hn (h₁.trans h₂.symm)))
  · rintro ⟨μ, hm, rfl, h₁⟩ ⟨ν, hn, rfl, h₂⟩
    exact (p.manRank i).injective (Fin.val_injective
      (enter_value (stable p) (row p i) hm hn (h₁.trans h₂.symm)))

private lemma col_eq {μ ν : Matching n} {i j : Fin n} (h : ν j = μ i)
    (he : col p (μ i) μ = col p (μ i) ν) : i = j := by
  have back : ν.symm (μ i) = j := (congrArg ν.symm h.symm).trans (Equiv.symm_apply_apply _ _)
  simp only [col, Equiv.symm_apply_apply, back] at he
  apply (p.womanRank (μ i)).injective
  omega

theorem col_unique {C : Family n} {i j w : Fin n} :
    (departs p C i w → departs p C j w → i = j) ∧
    (arrives p C i w → arrives p C j w → i = j) := by
  constructor
  · rintro ⟨μ, hm, rfl, h₁⟩ ⟨ν, hn, h, h₂⟩
    rw [(same_slot p hm i).2] at h₁
    rw [(same_slot p hn j).2, h] at h₂
    exact col_eq p h (leave_value _ _ hm hn (h₁.trans h₂.symm))
  · rintro ⟨μ, hm, rfl, h₁⟩ ⟨ν, hn, h, h₂⟩
    rw [(same_slot p hm i).1] at h₁
    rw [(same_slot p hn j).1, h] at h₂
    exact col_eq p h (enter_value _ _ hm hn (h₁.trans h₂.symm))

#print axioms polar
#print axioms same_slot
#print axioms comparable
#print axioms outgoing
#print axioms incoming
#print axioms balance
#print axioms row_unique
#print axioms col_unique
#print axioms event_size

end
end IrvingLeather.RankHistory
