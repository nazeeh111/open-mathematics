import PowerStep

/-!
The first sixty coordinates are collected in increasing order. All
remaining generators have weight at least six and commute. Already
retired factors accumulate on the right in a single pass.
-/

namespace UniversalInvolutionGroup.PC.Power.Batch

def highOnly (s : Factors) := ∀ u ∈ s, 60 ≤ u.1.val
def pivots := letters.take 60
def lastIndices := letters.drop 60

theorem mem_pivots (i : Index) : i ∈ pivots ↔ i.val < 60 := by
  rw [pivots, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, e⟩
    simp only [List.getElem_take, letters, List.getElem_finRange] at e
    rw [List.length_take] at hj
    have eq : j = i.val := congrArg Fin.val e
    omega
  · intro h
    refine ⟨i.val, by rw [letters, List.length_take, List.length_finRange]; omega, ?_⟩
    rw [List.getElem_take]
    simp only [letters, List.getElem_finRange]
    exact Fin.ext rfl

theorem high_min {i : Index} (h : 60 ≤ i.val) : 6 ≤ table.weight i :=
  (table_cut i (by decide : 6 ≤ 20)).mp h

def sweep : List Index → Factors → Factors → Factors × Factors
  | [], xs, tail => ([], xs ++ tail)
  | i :: s, xs, tail =>
    let r := gatherAt i xs
    let z := sweep s r.rest.live (r.rest.parked ++ tail)
    ((i,r.bits) :: z.1, z.2)

variable {A : Type} (C : Coordinates table A) (k : Nat)
local infixr:70 " * " => C.G.mul

theorem sweep_sound (ps : List Index) (xs tail : Factors)
    (hs : ps.Pairwise (· < ·)) (hb : ∀ j ∈ ps, j.val < 60)
    (hc : ∀ i ∈ ps, ∀ j : Index, i < j → j.val < 60 → j ∈ ps)
    (cover : ∀ u ∈ xs, u.1 ∈ ps ∨ 60 ≤ u.1.val) (ht : highOnly tail) :
    (sweep ps xs tail).1.map Prod.fst = ps ∧ highOnly (sweep ps xs tail).2 ∧
    value C k xs * value C k tail =
      value C k (sweep ps xs tail).1 * value C k (sweep ps xs tail).2 := by
  induction ps generalizing xs tail with
  | nil =>
    simp only [sweep, List.map_nil, value_append, value, C.G.oneMul, true_and, and_true]
    intro u hu
    rcases List.mem_append.mp hu with hx | hy
    · exact (cover u hx).resolve_left (by simp)
    · exact ht u hy
  | cons i ps ih =>
    obtain ⟨first, hp⟩ := List.pairwise_cons.mp hs
    have hi := hb i List.mem_cons_self
    have le (u : Factor) (hu : u ∈ xs) : i ≤ u.1 := by
      rcases cover u hu with mem | large
      · rcases List.mem_cons.mp mem with e | h
        · rw [e]; exact Nat.le_refl _
        · exact Nat.le_of_lt (first _ h)
      · exact Nat.le_trans (Nat.le_of_lt hi) large
    obtain ⟨hr,he⟩ := gather_correct C k hi le
    have upper (j : Index) (lt : i < j) (b : j.val < 60) : j ∈ ps :=
      (List.mem_cons.mp (hc i List.mem_cons_self j lt b)).resolve_left
        (fun e => Nat.lt_irrefl _ (e ▸ lt))
    have cov (u) (hu : u ∈ (gatherAt i xs).rest.live) : u.1 ∈ ps ∨ 60 ≤ u.1.val := by
      by_cases b : u.1.val < 60
      · exact .inl (upper _ (hr.1 _ hu) b)
      · exact .inr (by omega)
    have parked : highOnly ((gatherAt i xs).rest.parked ++ tail) := by
      intro u hu
      exact (List.mem_append.mp hu).elim (hr.2 u) (ht u)
    obtain ⟨order, high, eq⟩ := ih _ _ hp
      (fun j hj => hb j (List.mem_cons_of_mem _ hj))
      (fun j hj r lt b => upper r (Nat.lt_trans (first j hj) lt) b) cov parked
    simp only [sweep, List.map_cons, order, List.cons.injEq, true_and]
    refine ⟨high, ?_⟩
    rw [he, accounted, C.G.assoc, C.G.assoc, ← value_append, eq, value, C.G.assoc]

def collectBatch (s : Factors) := sweep pivots s []

theorem collection (s : Factors) :
    (collectBatch s).1.map Prod.fst = pivots ∧ highOnly (collectBatch s).2 ∧
    value C k s = value C k (collectBatch s).1 * value C k (collectBatch s).2 := by
  have h := sweep_sound C k pivots s [] ((fin_order 268).take)
    (fun j hj => (mem_pivots j).mp hj) (fun _ _ j _ b => (mem_pivots j).mpr b)
    (fun u _ => by rw [mem_pivots]; omega) (by simp [highOnly])
  simpa only [collectBatch, value, C.G.mulOne] using h

#print axioms collection

end UniversalInvolutionGroup.PC.Power.Batch
