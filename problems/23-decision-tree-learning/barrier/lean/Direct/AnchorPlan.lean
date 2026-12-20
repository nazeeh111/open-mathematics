import Direct.AnchorTrace
import Direct.AnchorCoin

/-! The actual tree determined by the truncated coefficient tables. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt

variable {I K : Type} [DecidableEq I] [Field K]

def viable (d : ℕ) (E : Finset I) (H : Finset (Finset I)) (i : I) :=
  i ∉ E ∧ H.card ≤ d * freq H i

/-- A query reads its own variable only. Freshness is checked separately. -/
def plan (d : ℕ) : ℕ → Map I K → Finset I → Finset (Finset I) → DT I
  | 0,p,_,_ => .leaf (decide (p ∅ ≠ 0))
  | n+1,p,E,H =>
    if H.Nonempty then
      if h : ∃ i, viable d E H i then
        let i := Classical.choose h
        let left := pin p i false
        let right := pin p i true
        .ask i
          (plan d n left (insert i E) (advance left ∅ H i))
          (plan d n right (insert i E) (advance right {i} H i))
      else .leaf false
    else .leaf (decide (p ∅ ≠ 0))

def within : ℕ → DT I → Prop
  | _, .leaf _ => True
  | 0, .ask _ _ _ => False
  | n+1, .ask _ l r => within n l ∧ within n r

theorem plan_ok (d n : ℕ) (p : Map I K) (E : Finset I) (H : Finset (Finset I)) :
    fresh (plan d n p E H) ∧ Disjoint E (footprint (plan d n p E H)) ∧
    within n (plan d n p E H) := by
  induction n generalizing p E H with
  | zero => simp [plan,footprint,fresh,within]
  | succ n ih =>
    by_cases hp : H.Nonempty
    · by_cases q : ∃ i, viable d E H i
      · let i := Classical.choose q
        let left := pin p i false
        let right := pin p i true
        obtain ⟨fl,dl,wl⟩ := ih left (insert i E) (advance left ∅ H i)
        obtain ⟨fr,dr,wr⟩ := ih right (insert i E) (advance right {i} H i)
        have unused : i ∉ E := (Classical.choose_spec q).1
        rw [plan,if_pos hp,dif_pos q]
        rw [fresh,footprint,within]
        have sl := dl.mono_left (subset_insert i E)
        have sr := dr.mono_left (subset_insert i E)
        refine ⟨⟨disjoint_left.mp dl (mem_insert_self _ _),
          disjoint_left.mp dr (mem_insert_self _ _),fl,fr⟩,?_,wl,wr⟩
        apply disjoint_left.mpr
        intro j hj mem
        rcases mem_insert.mp mem with rfl | more
        · exact unused hj
        exact (mem_union.mp more).elim (disjoint_left.mp sl hj) (disjoint_left.mp sr hj)
      simp [plan,hp,q,fresh,within,footprint]
    simp [plan,hp,fresh,within,footprint]

theorem same_mark (p : Map I K) {Y Z : Finset I} (H : Finset (Finset I)) (i : I)
    (e : i ∈ Y ↔ i ∈ Z) : advance p Y H i = advance p Z H i := by
  simp [advance,allowed,e]

def moveTo (d n : ℕ) (p : Map I K) (E : Finset I) (H : Finset (Finset I))
    (i : I) (y : Input I) :=
  let child := pin p i (y i)
  plan d n child (insert i E)
    (advance child (if y i then {i} else ∅) H i)

variable [Fintype I]

theorem branch_eq (d n : ℕ) (f : Map I K) {E : Finset I} (H : Finset (Finset I))
    {i : I} (hi : i ∉ E) (y : Input I) :
    let child := fixAt (insert i E) (full y) f
    moveTo d n (fixAt E (full y) f) E H i y =
      plan d n child (insert i E) (advance child (full y) H i) := by
  have bit : decide (i ∈ full y) = y i := by cases h : y i <;> simp [full,h]
  have eq : i ∈ (if y i then ({i} : Finset I) else ∅) ↔ i ∈ full y := by
    cases h : y i <;> simp [full,h]
  dsimp [moveTo]
  rw [next hi,bit,same_mark _ _ i eq]

end Hunt

end Direct.Anchor
