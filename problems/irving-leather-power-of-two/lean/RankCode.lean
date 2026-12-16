import RankSlots

/-! Injection into the ideals of the shared-men order, with both rank costs. -/
namespace IrvingLeather.RankHistory
open StableMarriage Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 150000

variable {n : ℕ} (p : Profile n)

/-- Ideals for the order generated just by shared men. -/
def ideal (I : Finset (Family n)) : Prop :=
  I ⊆ events p ∧ ∀ (i : Fin n) C D, C ∈ cuts (stable p) (row p i) →
    D ∈ cuts (stable p) (row p i) → C ⊆ D → C ∈ I → D ∈ I

def ideals := (events p).powerset.filter (ideal p)
def code (μ : Matching n) := (events p).filter fun C => μ ∈ C

theorem code_mem (μ : Matching n) : code p μ ∈ ideals p := by
  have sub : code p μ ⊆ events p := filter_subset _ _
  refine mem_filter.mpr ⟨mem_powerset.mpr sub, sub, ?_⟩
  intro i C D _ hd hcd hc
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, hd⟩,
    hcd (mem_filter.mp hc).2⟩

private theorem separates {μ ν : Matching n} (hm : μ ∈ stable p) (hn : ν ∈ stable p)
    (i : Fin n) (less : row p i μ < row p i ν) : code p μ ≠ code p ν := by
  let D := enter (stable p) (row p i) ν
  have no : μ ∉ D := fun hh => (not_le_of_gt less) ((in_enter _ _ _ _).mp hh).2
  have cut : D ∈ cuts (stable p) (row p i) :=
    (cut_iff _ _ _).mpr ⟨fun e => no (e.symm ▸ hm), ν, hn, rfl⟩
  have yes : D ∈ code p ν := mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨i,mem_univ _,cut⟩, (in_enter _ _ _ _).mpr ⟨hn,le_rfl⟩⟩
  intro eq
  rw [← eq] at yes
  exact no (mem_filter.mp yes).2

theorem injective_code : Set.InjOn (code p) (stable p : Set (Matching n)) := by
  intro μ hm ν hn eq
  apply Equiv.ext
  intro i
  apply (p.manRank i).injective
  apply Fin.val_injective
  change row p i μ = row p i ν
  exact le_antisymm (le_of_not_gt fun h => separates p hn hm i h eq.symm)
                    (le_of_not_gt fun h => separates p hm hn i h eq)

theorem count_le : numStableMatchings p ≤ (ideals p).card := by
  have eq : numStableMatchings p = (stable p).card := by
    simp [numStableMatchings, stable, Fintype.card_subtype]
  rw [eq]
  exact card_le_card_of_injOn (code p) (fun μ _ => code_mem p μ) (injective_code p)

section OrderStats
variable {α : Type*} (F : Finset α) (s : α → ℕ)

theorem early_bound (a : α) (P : Finset α → Prop) [DecidablePred P]
    (inside : ∀ C, P C → a ∈ C) :
    ((cuts F s).filter P).card ≤ s a := by
  let chooseCut := fun r => F.filter fun b => r < s b
  have sub : (cuts F s).filter P ⊆ (range (s a)).image chooseCut := by
    intro C hc
    obtain ⟨hcut, mem⟩ := mem_filter.mp hc
    obtain ⟨_, b, _, rfl⟩ := (cut_exit _ _ _).mp hcut
    exact mem_image.mpr ⟨s b, mem_range.mpr ((in_leave _ _ _ _).mp (inside _ mem)).2, rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)

theorem late_bound {a : α} (ha : a ∈ F) {N : ℕ} (bound : ∀ b, s b < N)
    (P : Finset α → Prop) [DecidablePred P] (outside : ∀ C, P C → a ∉ C) :
    ((cuts F s).filter P).card ≤ N - 1 - s a := by
  let chooseCut := fun r => F.filter fun b => r + (s a + 1) ≤ s b
  have sub : (cuts F s).filter P ⊆
      (range (N - 1 - s a)).image chooseCut := by
    intro C hc
    obtain ⟨hcut, mem⟩ := mem_filter.mp hc
    obtain ⟨_, b, _, rfl⟩ := (cut_iff _ _ _).mp hcut
    have h : s a < s b := lt_of_not_ge fun le => outside _ mem ((in_enter _ _ _ _).mpr ⟨ha,le⟩)
    refine mem_image.mpr ⟨s b - (s a + 1), mem_range.mpr ?_, ?_⟩
    · have := bound b
      omega
    · have eq : s b - (s a + 1) + (s a + 1) = s b := by omega
      simp only [chooseCut, eq, enter]
  exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)

end OrderStats

def weight (I : Finset (Family n)) := ∑ C ∈ I, (actors p C).card

def forward (μ : Matching n) := ∑ i, row p i μ
def backward (μ : Matching n) := ∑ i, (n - 1 - row p i μ)

lemma degree_sum (P : Family n → Prop) [DecidablePred P] :
    weight p ((events p).filter P) =
    ∑ i, ((cuts (stable p) (row p i)).filter P).card := by
  unfold weight
  simp only [actors, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have eq : ((events p).filter P).filter (fun C => C ∈ cuts (stable p) (row p i)) =
      (cuts (stable p) (row p i)).filter P := by
    ext C
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨mem_biUnion.mpr
      ⟨i,mem_univ _,h.1⟩, h.2⟩,h.1⟩⟩
  simpa only [card_filter] using congrArg Finset.card eq

theorem front_cost (μ : Matching n) : weight p (code p μ) ≤ forward p μ := by
  unfold code forward
  rw [degree_sum p (fun C => μ ∈ C)]
  refine sum_le_sum ?_
  intro i _
  exact early_bound (stable p) (row p i) μ (fun C => μ ∈ C) (fun _ h => h)

theorem back_cost {μ : Matching n} (hm : μ ∈ stable p) :
    weight p (events p \ code p μ) ≤ backward p μ := by
  have eq : events p \ code p μ = (events p).filter fun C => μ ∉ C := by
    ext C
    simp only [mem_sdiff, code, mem_filter]
    exact ⟨fun h => ⟨h.1, fun e => h.2 ⟨h.1,e⟩⟩, fun h => ⟨h.1, fun e => h.2 e.2⟩⟩
  unfold backward
  rw [eq, degree_sum p (fun C => μ ∉ C)]
  refine sum_le_sum ?_
  intro i _
  exact late_bound (stable p) (row p i) hm (fun ν => (p.manRank i (ν i)).isLt)
    (fun C => μ ∉ C) (fun _ h => h)

theorem polynomial_le (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∑ μ ∈ stable p, q ^ forward p μ ≤ ∑ I ∈ ideals p, q ^ weight p I := by
  calc
    _ ≤ ∑ μ ∈ stable p, q ^ weight p (code p μ) :=
      sum_le_sum fun μ _ => pow_le_pow_of_le_one h0 h1 (front_cost p μ)
    _ = ∑ I ∈ (stable p).image (code p), q ^ weight p I :=
      (sum_image (f := fun I => q ^ weight p I) (injective_code p)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro I hi
      obtain ⟨μ,_,rfl⟩ := mem_image.mp hi
      exact code_mem p μ) (fun _ _ _ => pow_nonneg h0 _)

theorem reverse_polynomial_le (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∑ μ ∈ stable p, q ^ backward p μ ≤ ∑ I ∈ ideals p, q ^ weight p (events p \ I) := by
  calc
    _ ≤ ∑ μ ∈ stable p, q ^ weight p (events p \ code p μ) :=
      sum_le_sum fun _ h => pow_le_pow_of_le_one h0 h1 (back_cost p h)
    _ = ∑ I ∈ (stable p).image (code p), q ^ weight p (events p \ I) :=
      (sum_image (f := fun I => q ^ weight p (events p \ I)) (injective_code p)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro I hi
      obtain ⟨μ,_,rfl⟩ := mem_image.mp hi
      exact code_mem p μ) (fun _ _ _ => pow_nonneg h0 _)


#print axioms code_mem
#print axioms injective_code
#print axioms count_le
#print axioms front_cost
#print axioms back_cost
#print axioms polynomial_le
#print axioms reverse_polynomial_le

end
end IrvingLeather.RankHistory
