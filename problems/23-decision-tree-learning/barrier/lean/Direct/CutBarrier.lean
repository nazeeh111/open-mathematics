import Direct.CutUniform

/-! A certificate ruling out successful rank search under prescribed answers. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I]

def fixOn (C : Set (Word I)) (P : Finset I) (x : Word I) :=
  {y ∈ C | ∀ j ∈ P, y j = x j}

variable {C : Set (Word I)} {P G S : Finset I} {z : Word I}
  {b : Bool} {i : I}

omit [DecidableEq I] in
@[simp] theorem no_pins (C : Set (Word I)) (x : Word I) :
    fixOn C ∅ x = C := by ext; simp [fixOn]

theorem add_pin (p : i ∉ P) (x : Word I) (b : Bool) :
    fixOn C (insert i P) (Function.update x i b) = fixOn (face C i b) P x := by
  ext y
  constructor
  · rintro ⟨e,a⟩
    have v := a i (mem_insert_self ..)
    rw [Function.update_self] at v
    refine ⟨⟨e,v⟩,fun j m => ?_⟩
    have k := a j (mem_insert_of_mem m)
    rwa [Function.update_of_ne (show j ≠ i from fun h => p (h ▸ m))] at k
  · rintro ⟨⟨e,a⟩,w⟩
    refine ⟨e,fun j m => ?_⟩
    rcases mem_insert.mp m with rfl|m
    · rw [Function.update_self]
      exact a
    · rw [Function.update_of_ne (show j ≠ i from fun h => p (h ▸ m))]
      exact w _ m

/-- Follow z on the reserved set G, and the lower rank arm elsewhere. -/
def barred (A : Rules I) (S G : Finset I) (C : Set (Word I))
    (z : Word I) (r : ℕ) : Prop :=
  ∀ P ⊆ S, ∀ x : Word I, (P \ G).card ≤ r → (∀ j ∈ P, j ∈ G → x j = z j) →
    A (fixOn C P x) = none

variable {A : Rules I} {r d k : ℕ} {t : Budget.Tree I}

theorem bars_child (h : barred A S G C z r) (m : i ∈ S)
    (step : if i ∈ G then b = z i ∧ k ≤ r else k < r) :
    barred A (S.erase i) G (face C i b) z k := by
  intro P u x cnt forced
  have p : i ∉ P := fun hi => (mem_erase.mp (u hi)).1 rfl
  rw [← add_pin p]
  refine h _ (insert_subset m (fun j n => (mem_erase.mp (u n)).2)) _ ?_ ?_
  · by_cases g : i ∈ G
    · rw [if_pos g] at step
      have e : insert i P \ G = P \ G := by
        ext j
        by_cases a : j = i
        · subst j; simp [g]
        · simp [a]
      rw [e]
      exact cnt.trans step.2
    · rw [if_neg g] at step
      have e : insert i P \ G = insert i (P \ G) := by
        ext j
        by_cases a : j = i
        · subst j; simp [g]
        · simp [a]
      rw [e]
      have := card_insert_le i (P \ G)
      omega
  · intro j n g
    rcases mem_insert.mp n with e|e
    · subst j
      rw [if_pos g] at step
      rw [Function.update_self,step.1]
    · have v := (mem_erase.mp (u e)).1
      rw [Function.update_of_ne v]
      exact forced j e g

theorem one_less (m : i ∈ S) (g : i ∈ G) :
    (S.erase i ∩ G).card < (S ∩ G).card := by
  have e : S.erase i ∩ G = (S ∩ G).erase i := by
    ext j
    simp [and_assoc]
  rw [e]
  exact card_erase_lt_of_mem (mem_inter.mpr ⟨m,g⟩)

theorem no_run (p : Run A d S C r t) (h : barred A S G C z r)
    (room : r + (S ∩ G).card < d) : False := by
  induction p with
  | edge => omega
  | @early r d S C b e =>
    have a := h ∅ (empty_subset _) z (by simp) (by simp)
    simp [e] at a
  | @split r d S C i b u w pos m _ _ lo hi =>
    by_cases g : i ∈ G
    · have q := one_less m g
      by_cases a : b = z i
      · exact lo (bars_child h m (by rw [if_pos g]; exact ⟨a,by omega⟩)) (by omega)
      · have e : (!b) = z i := by cases b <;> cases v : z i <;> simp_all
        exact hi (bars_child h m (by rw [if_pos g]; exact ⟨e,le_rfl⟩)) (by omega)
    · have sub : S.erase i ∩ G ⊆ S ∩ G := inter_subset_inter (erase_subset _ _) Subset.rfl
      have l := card_le_card sub
      exact lo (bars_child h m (by rw [if_neg g]; omega)) (by omega)

theorem failed (h : barred A S G C z r) (room : r+(S ∩ G).card < d) :
    search A d S C r = none := by
  cases e : search A d S C r with
  | none => rfl
  | some u => exact (no_run (trace e) h room).elim

end Direct.Cut
