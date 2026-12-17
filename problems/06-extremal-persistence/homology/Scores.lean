import RankTrace
import Orders

/-! Recompute every entry by kernel reduction. The lists are comparison
targets. They supply no decision procedure and acceptance is unconditional. -/

namespace FlagPersistence

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def sectionSevenTrace : List ℕ :=
  [0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 8,
    9, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 17, 18, 19, 20,
    20, 21, 22, 23, 24, 25, 20, 15, 15, 10, 10, 10, 8, 6, 6,
    4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]

theorem sectionSeven_checked : check sectionSeven = some sectionSevenTrace := by
  decide +kernel

theorem sectionSeven_trace (K : Type*) [Field K] :
    traceFrom K 0 sectionSeven = sectionSevenTrace :=
  check_sound K sectionSeven_checked

theorem sectionSeven_total (K : Type*) [Field K] : total K sectionSeven = 519 := by
  rw [total, sectionSeven_trace]
  decide +kernel

#print axioms sectionSeven_total

def competitorTrace : List ℕ :=
  [0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 8,
    9, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 17, 18, 19, 20,
    20, 21, 22, 23, 24, 20, 16, 16, 12, 12, 12, 8, 8, 8, 8,
    4, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]

theorem competitor_checked : check competitor = some competitorTrace := by
  decide +kernel

theorem competitor_trace (K : Type*) [Field K] :
    traceFrom K 0 competitor = competitorTrace :=
  check_sound K competitor_checked

theorem competitor_total (K : Type*) [Field K] : total K competitor = 520 := by
  rw [total, competitor_trace]
  decide +kernel

#print axioms competitor_total

theorem strict_gap (K : Type*) [Field K] :
    Edgewise sectionSeven ∧ Edgewise competitor ∧
    total K sectionSeven = 519 ∧ total K competitor = 520 ∧
    ¬ ∀ order, Edgewise order → total K order ≤ total K sectionSeven := by
  refine ⟨orders_valid.1, orders_valid.2.1, sectionSeven_total K, competitor_total K, ?_⟩
  intro h
  have c := h competitor orders_valid.2.1
  rw [competitor_total, sectionSeven_total] at c
  omega

#print axioms strict_gap

end FlagPersistence
