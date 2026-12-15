import DistinctLags
import Erase

/-! Compatibility of the translations at orders 333 and 111.

The input to this module is the pair of *additive* consequences of
the cyclotomic argument in the paper. No assertion about ideals is
formalized here.
-/
namespace Legendre.Columns
open Finset

abbrev C := ZMod 333
abbrev R := ZMod 111
abbrev J := ZMod 37

def ρ : R →+ J :=
  (ZMod.castHom (by decide : 37 ∣ 111) (ZMod 37)).toAddMonoidHom

theorem onto : Function.Surjective ρ := fun j =>
  ⟨(j.val : R), by simp [ρ]⟩

theorem link (x : C → ℤ) : project ρ (project p111 x) = project p37 x := by
  have e : ρ.comp p111 = p37 := by
    apply AddMonoidHom.ext
    intro i
    rw [← ZMod.natCast_zmod_val i]
    change ZMod.castHom (by decide : 37 ∣ 111) (ZMod 37) (cut111 (i.val : C)) =
      cut37 (i.val : C)
    simp only [map_natCast]
  funext j
  rw [project_chain,e]

theorem three (w : R → ℤ) (s : R) :
    project ρ w (ρ s) = w s + w (s+37) + w (s+74) := by
  have ab : s ≠ s+37 := by simpa [ne_comm] using (show (0:R) ≠ 37 by decide)
  have ac : s ≠ s+74 := by simpa [ne_comm] using (show (0:R) ≠ 74 by decide)
  have bc : s+37 ≠ s+74 := by simpa using (show (37:R) ≠ 74 by decide)
  have eq : ({s,s+37,s+74} : Finset R) =
      univ.filter (fun i => ρ i = ρ s) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;>
        simp [map_add,show ρ 37 = 0 by decide,show ρ 74 = 0 by decide]
    · rw [fibers ρ onto 3 (by simp [ZMod.card])]
      simp [ab,ac,bc]
  unfold project
  rw [← sum_filter, ← eq]
  simp [ab,ac,bc,add_assoc]

/-- Agreement after erasing all constant triples gives a pointwise
threefold difference on the projected rows. -/
theorem erased_difference {a c : C → ℤ}
    (sa : ∀ i, a i = 1 ∨ a i = -1) (sc : ∀ i, c i = 1 ∨ c i = -1)
    (eq : Erase.erased a = Erase.erased c) (i : C) :
    project p111 c (p111 i) - project p111 a (p111 i) = 3*(c i-a i) := by
  have v (j : C) : c (j+111)-a (j+111) = c j-a j := by
    have k : Erase.step a = Erase.step c := by
      rw [← Erase.step_erased a, ← Erase.step_erased c, eq]
    have h := congrFun k j
    unfold Erase.step at h
    rw [bit_rep sc (j+111),bit_rep sa (j+111),bit_rep sc j,bit_rep sa j]
    omega
  have w := v (i+111)
  rw [add_assoc,show (111:C)+111=222 by decide] at w
  rw [column_three,column_three]
  have u := v i
  omega

def Cong (x y : R → ℤ) := ∀ t, x t % 3 = y t % 3
def Period (x y : R → ℤ) (l : R) :=
  ∀ t, y (t+37)-x (t+37+l) = y t-x (t+l)

theorem effective {x y : R → ℤ} (h : Cong x y) {l : R} (p : Period x y l) (j : J) :
    project ρ x (j+ρ l) % 3 = project ρ x j % 3 := by
  obtain ⟨t,rfl⟩ := onto j
  rw [← map_add,three,three,add_right_comm t l 37,add_right_comm t l 74]
  have a := p t
  have b := p (t+37)
  rw [add_assoc,show (37:R)+37=74 by decide] at b
  have h0 := h t
  have h1 := h (t+37)
  have h2 := h (t+74)
  omega

theorem shift_corr {x : J → ℤ} {j : J} (h : ∀ i, x (i+j) % 3 = x i % 3) :
    3 ∣ corr x j - corr x 0 := by
  unfold corr
  rw [← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [add_zero,← mul_sub]
  have u := h i
  exact dvd_mul_of_dvd_right (by omega) _

theorem no_shift {a b : C → ℤ} (h : IsPair a b) {j : J}
    (x : ∀ i, project p37 a (i+j) % 3 = project p37 a i % 3)
    (y : ∀ i, project p37 b (i+j) % 3 = project p37 b i % 3) : j=0 := by
  by_contra hj
  have s := shift_corr x
  have t := shift_corr y
  have e := compression h p37 9 (fibers p37 onto37 9 (by simp [ZMod.card]))
  have f := e j
  have g := e 0
  rw [if_neg hj] at f
  rw [if_pos rfl] at g
  omega

theorem zero_in_kernel {x y : R → ℤ} (mass : (∑ i, x i)=1) (h : Cong x y)
    {l : R} (p : Period x y l) (k : ρ l=0) : l=0 := by
  have cases : ∀ s : R, ρ s=0 → s=0 ∨ s=37 ∨ s=74 := by decide
  by_contra ne
  have bad (j : J) : 3 ∣ project ρ x j := by
    obtain ⟨t,rfl⟩ := onto j
    rw [three]
    have a := h t
    have b := h (t+37)
    have u := p t
    rcases (cases l k).resolve_left ne with rfl|rfl
    · rw [add_assoc,show (37:R)+37=74 by decide] at u
      omega
    · rw [add_assoc,show (37:R)+74=0 by decide,add_zero] at u
      omega
  have z : 3 ∣ ∑ j, project ρ x j := Finset.dvd_sum fun j _ => bad j
  rw [project_sum, mass] at z
  omega

theorem align {a b : C → ℤ} (h : IsPair a b) {x y : R → ℤ} {l : R}
    (ma : Cong (project p111 a) x) (mb : Cong (project p111 b) y)
    (pa : Period (project p111 a) x l) (pb : Period (project p111 b) y l) : l=0 := by
  have u := effective ma pa
  have v := effective mb pb
  rw [link] at u v
  exact zero_in_kernel ((project_sum ..).trans h.2.1) ma pa (no_shift h u v)

/-- A constant difference across the three projected entries forces
the same difference on the nine individual signs. -/
theorem restore {a c : C → ℤ} (sa : ∀ i, a i = 1 ∨ a i = -1)
    (sc : ∀ i, c i = 1 ∨ c i = -1) (e : Erase.erased a = Erase.erased c)
    (p : Period (project p111 a) (project p111 c) 0) (i : C) :
    c (i+37)-a (i+37) = c i-a i := by
  have t := erased_difference sa sc e (i+37)
  rw [map_add,show p111 37 = 37 by decide] at t
  have u := erased_difference sa sc e i
  have v := p (p111 i)
  simp only [add_zero] at v
  omega

theorem aligned_columns {a b c d : C → ℤ} (h : IsPair a b) (g : IsPair c d)
    (ea : Erase.erased a = Erase.erased c) (eb : Erase.erased b = Erase.erased d)
    {l : R}
    (pa : Period (project p111 a) (project p111 c) l)
    (pb : Period (project p111 b) (project p111 d) l) :
    l=0 ∧ ∀ i : C, c (i+37)-a (i+37) = c i-a i ∧ d (i+37)-b (i+37) = d i-b i := by
  have ha := fun i => (h.1 i).1
  have hb := fun i => (h.1 i).2
  have hc := fun i => (g.1 i).1
  have hd := fun i => (g.1 i).2
  have ma : Cong (project p111 a) (project p111 c) := by
    intro t
    obtain ⟨i,rfl⟩ := onto111 t
    have v := erased_difference ha hc ea i
    omega
  have mb : Cong (project p111 b) (project p111 d) := by
    intro t
    obtain ⟨i,rfl⟩ := onto111 t
    have v := erased_difference hb hd eb i
    omega
  have u := align h ma mb pa pb
  subst l
  exact ⟨rfl, fun i => ⟨restore ha hc ea pa i, restore hb hd eb pb i⟩⟩

end Legendre.Columns
