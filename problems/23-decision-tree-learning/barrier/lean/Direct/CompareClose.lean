import Direct.CompareOrder

/-! Testing the lists after closing them under successful swaps. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

def generates (K : ListOf I) (x : Finset I) : Prop := ∃ C ∈ K, C ⊆ x

def listTest (K : ListOf I) (i j : I) : Prop :=
  ∀ C ∈ K, j ∈ C → i ∉ C → generates K (insert i (C.erase j))

omit [DecidableEq I] in
theorem generator {K : ListOf I} {C : Finset I} (h : C ∈ K) : generates K C :=
  ⟨_,h,Subset.rfl⟩

omit [DecidableEq I] in
theorem generate_more {K : ListOf I} {x y : Finset I} (e : generates K x) (s : x ⊆ y) :
    generates K y := by
  obtain ⟨C,h,sub⟩ := e
  exact ⟨C,h,sub.trans s⟩

theorem list_exact {K : ListOf I} {i j : I} : listTest K i j ↔ wins (generates K) i j := by
  constructor
  · rintro h x _ ni ⟨C,hC,le⟩
    by_cases z : j ∈ C
    · have a := h C hC z (fun s => ni (le s))
      exact generate_more a (by
        intro v hv
        rcases mem_insert.mp hv with rfl|a
        · exact mem_insert_self ..
        exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp a).1,le (mem_erase.mp a).2⟩))
    refine ⟨C,hC,?_⟩
    intro v hv
    exact mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl;exact z hv,le hv⟩)
  exact fun h C hC jC ni => h C jC ni (generator hC)

theorem generated_trans {K : ListOf I} {i j k : I} (a : listTest K i j) (b : listTest K j k) :
    listTest K i k :=
  list_exact.mpr (pass_win (list_exact.mp a) (list_exact.mp b))

/-- Every recorded term is positive, and every positive swap has a recorded term. -/
def closed (f : Labels I) (K : ListOf I) : Prop :=
  (∀ C ∈ K, f C) ∧
  ∀ C ∈ K, ∀ i j, j ∈ C → i ∉ C → f (insert i (C.erase j)) →
    generates K (insert i (C.erase j))

theorem keep_comparison {f : Labels I} {K : ListOf I} (h : closed f K)
    {i j : I} (w : wins f i j) : listTest K i j :=
  fun C hC jC ni => h.2 C hC i j jC ni (w C jC ni (h.1 _ hC))

theorem generated_sound {f : Labels I} {K : ListOf I} (h : closed f K)
    (up : Monotone f) {x : Finset I} (v : generates K x) : f x := by
  obtain ⟨C,a,s⟩ := v
  exact up s (h.1 C a)

variable [Fintype I]

def phase (f : Labels I) (b : Bool) := if b then f else dual f
def observed (K : Bool → ListOf I) (i j : I) := ∀ b, listTest (K b) i j

omit [Fintype I] in
theorem observed_trans {K : Bool → ListOf I} {i j k : I} (u : observed K i j)
    (v : observed K j k) : observed K i k := fun b => generated_trans (u b) (v b)

theorem true_kept {K : Bool → ListOf I} {f : Labels I}
    (h : ∀ b, closed (phase f b) (K b)) {i j : I} (w : wins f i j) :
    observed K i j := by
  intro b
  exact keep_comparison (h b) (by cases b;exact dual_win w;exact w)

theorem phase_mono {f : Labels I} (up : Monotone f) (b : Bool) : Monotone (phase f b) := by
  cases b
  · intro x y le no yes
    exact no (up (show univ \ y ⊆ univ \ x from sdiff_subset_sdiff Subset.rfl le) yes)
  exact up

end Direct.Compare
