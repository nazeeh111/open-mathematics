import Sharp
import LiftCounts

/-!
The four explicit words in Table 1 of the degree-twelve paper.
Digit i in base four stands for twice that digit minus three.
This checks the printed projections and the exact remaining condition.
It does not assume that the signs above these sums are invariant.
-/
namespace Legendre.ThirdPairs

open Sharp (dig entry tally ac)
open LiftCounts (balanced)

abbrev I := ZMod 333
abbrev P := ZMod 111
set_option maxHeartbeats 30000000
set_option maxRecDepth 26000

def aI : ℕ := 5967185393958556329503586507180593977321780478563619782394766595538
def bI : ℕ := 958691074779786082658656114431551875860327912959866922680929686987
def aII : ℕ := 4117607445193640011544274381146705413752320497735211328734821522214
def bII : ℕ := 3657202208531974173884236417574113822401571561383748114974738302651

def lagTable (a b : ℕ) : Bool :=
  (List.range 111).all (fun j =>
    decide (ac a j + ac b j = (if j = 0 then 668 else 501)))

def admissible (a b : ℕ) : Prop :=
  tally (dig a) 111 = 167 ∧ tally (dig b) 111 = 167 ∧ lagTable a b = true

theorem first : admissible aI bI := by
  unfold admissible
  decide +kernel

theorem second : admissible aII bII := by
  unfold admissible
  decide +kernel

theorem project_ok {a b : ℕ} (ok : admissible a b) :
    Relaxation (entry a) (entry b) := by
  obtain ⟨ha,hb,ab⟩ := ok
  refine ⟨?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact ⟨Sharp.total ha, Sharp.eligible _⟩
    · rw [List.mem_singleton.mp h]
      exact ⟨Sharp.total hb, Sharp.eligible _⟩
  · intro j
    unfold lagTable at ab
    have h := of_decide_eq_true (List.all_eq_true.mp ab j.val (List.mem_range.mpr j.val_lt))
    rw [Sharp.identity ha,Sharp.identity hb]
    have hz : j.val = 0 ↔ j = 0 := by simp
    simp only [hz] at h
    split_ifs at * <;> omega

theorem projected :
    Relaxation (entry aI) (entry bI) ∧ Relaxation (entry aII) (entry bII) :=
  ⟨project_ok first, project_ok second⟩

theorem structure_table :
    ∀ i : P,
      entry aI (10*i) = entry aI i ∧ entry bI (10*i) = entry bI i ∧
      entry aII (10*i) = entry aII i ∧ entry bII (10*i) = entry bII i ∧
      (if i=0 then entry aI i=1 ∧ entry aII i=1 else
        entry aI (-i) = -entry aI i ∧ entry aII (-i) = -entry aII i) := by
  decide +kernel

theorem remaining {a b : I → ℤ}
    (h : ∀ i, (a i=1 ∨ a i= -1) ∧ (b i=1 ∨ b i= -1))
    {r : P → I} (hr : ∀ j, p111 (r j)=j)
    (tab : (project p111 a = entry aI ∧ project p111 b = entry bI) ∨
      (project p111 a = entry aII ∧ project p111 b = entry bII)) :
    IsPair a b ↔ ∀ s : I, p111 s ≠ 0 → balanced a b r s := by
  have z : Relaxation (project p111 a) (project p111 b) := by
    rcases tab with ⟨p,q⟩|⟨p,q⟩
    · rw [p,q]
      exact projected.1
    · rw [p,q]
      exact projected.2
  rw [LiftCounts.criterion h hr, and_iff_right z]

end Legendre.ThirdPairs
