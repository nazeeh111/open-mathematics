import Direct.CompareCount

/-! The earlier favorable answers outside a term must be failed swaps for its last variable. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def prefixSet (π : I → ℕ) (j : I) := univ.filter fun i => π i ≤ π j

def lastAt (π : I → ℕ) (C : Finset I) (j : I) :=
  j ∈ C ∧ C ⊆ prefixSet π j

omit [DecidableEq I] in
theorem last_unique {π : I → ℕ} (inj : Function.Injective π)
    {C : Finset I} {j k : I} (u : lastAt π C j) (v : lastAt π C k) : j = k :=
  inj (Nat.le_antisymm (mem_filter.mp (v.2 u.1)).2 (mem_filter.mp (u.2 v.1)).2)

/-- The unfavorable swaps at this signed certificate, among the
positions not yet peeled off from the end of the order. -/
def penalty (f : Labels I) (b : Bool) (V C : Finset I) (j : I) :=
  (V \ C).filter fun i => ¬phase f b (insert i (C.erase j))

def extras (m : Mark I) := m.extension \ m.cert

def regular (m : Mark I) (f : Labels I) (K : Bool → ListOf I) (π : I → ℕ) : Prop :=
  Trace f K m.label m.cert m.extension m.last ∧
    m.pins = prefixSet π m.last ∧ m.extension ⊆ m.pins ∧
      ∀ i ∈ m.pins, m.values i = favorable m.label m.extension i

theorem sorted_last {f : Labels I} {K : Bool → ListOf I} {π : I → ℕ}
    {m : Mark I} (ok : regular m f K π) (up : Monotone f) :
    lastAt π m.cert m.last :=
  ⟨final_pin ok.1 up,ok.1.below.trans (ok.2.1 ▸ ok.2.2.1)⟩

theorem miss {f : Labels I} {K : Bool → ListOf I} {π : I → ℕ}
    {m : Mark I} (ok : regular m f K π) (up : Monotone f) :
    extras m ⊆ penalty f m.label (prefixSet π m.last) m.cert m.last := by
  intro i hi
  obtain ⟨hm,hc⟩ := mem_sdiff.mp hi
  have ne : i ≠ m.last := fun e => hc (e.symm ▸ final_pin ok.1 up)
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_,hc⟩,?_⟩
  · rw [← ok.2.1]
    exact ok.2.2.1 hm
  intro yes
  apply ok.1.loses
  refine phase_mono up m.label ?_ yes
  intro u hu
  rcases mem_insert.mp hu with eq|h
  · subst u
    exact mem_erase.mpr ⟨ne,hm⟩
  exact mem_erase.mpr ⟨(mem_erase.mp h).1,ok.1.below (mem_erase.mp h).2⟩

theorem restore {f : Labels I} {K : Bool → ListOf I} {π : I → ℕ}
    {m : Mark I} (ok : regular m f K π) : m.extension = extras m ∪ m.cert := by
  exact (sdiff_union_of_subset ok.1.below).symm

theorem extras_ne {f : Labels I} {K : Bool → ListOf I} {π : I → ℕ} {m n : Mark I}
    (a : regular m f K π) (b : regular n f K π)
    (d : disagree m n) (eq : signature m = signature n) : extras m ≠ extras n := by
  intro e
  have l : m.label = n.label := congrArg Prod.fst eq
  have u : m.cert = n.cert := congrArg Prod.snd eq
  have v : m.extension = n.extension := by rw [restore a,restore b,e,u]
  obtain ⟨i,hi,hj,neq⟩ := d
  exact neq ((a.2.2.2 i hi).trans (by rw [l,v];exact (b.2.2.2 i hj).symm))

end Direct.Compare
