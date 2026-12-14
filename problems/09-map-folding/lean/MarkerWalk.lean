import UniversalOrder

/-!
A single prescribed direction word for every assignment of the
marks to three lanes. The 16-step blocks overlap in their marked step.
-/

namespace ThreeRows.Marks
open MapFolding.UniversalOrder

abbrev Code := Nat → Fin 3

def target (p : Fin 3) : Int := 2 + 2 * (p.val : Int)

def up (p : Fin 3) : List Int :=
  match p.val with
  | 0 => [2,1,2,3,4,5,6,7,8]
  | 1 => [4,3,4,5,6,7,8,7,8]
  | _ => [6,5,6,7,8,7,8,7,8]

def down (q : Fin 3) : List Int :=
  match q.val with
  | 0 => [9,8,7,6,5,4,3,2,1]
  | 1 => [9,8,9,8,7,6,5,4,3]
  | _ => [9,8,9,8,9,8,7,6,5]

def atStep (p q : Fin 3) (j : Nat) : Int :=
  if j < 9 then (up p).getD j 0 else (down q).getD (j-9) 0

def walk (v : Code) (i : Nat) := atStep (v (i/16)) (v (i/16+1)) (i%16)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem reset : ∀ p q s : Fin 3,
    atStep p q 16 = atStep q s 0 ∧ atStep p q 17 = atStep q s 1 ∧
    max (atStep p q 0) (atStep p q 1) = target p := by decide +kernel

def stepCondition (p q : Fin 3) (j : Nat) : Prop :=
  let x := atStep p q j
  let y := atStep p q (j+1)
  let z := atStep p q (j+2)
  let a := max x y
  let b := max y z
  (y = x+1 ∨ y = x-1) ∧ 0 ≤ a ∧
  (if j < 8 then (a < b ∨ a = b ∧ a%2 = 0)
  else (b < a ∨ b = a ∧ b%2 = 1))

instance (p q j) : Decidable (stepCondition p q j) := by unfold stepCondition; dsimp; infer_instance

theorem steps : ∀ p q : Fin 3, ∀ j : Fin 16, stepCondition p q j.val := by
  decide +kernel

private theorem at_offset (v : Code) (i k : Nat) (hk : k ≤ 2) :
    walk v (i+k) = atStep (v (i/16)) (v (i/16+1)) (i%16+k) := by
  unfold walk
  by_cases h : i%16+k < 16
  · rw [show (i+k)/16 = i/16 by omega, show (i+k)%16 = i%16+k by omega]
  rw [show (i+k)/16 = i/16+1 by omega]
  have facts := reset (v (i/16)) (v (i/16+1)) (v (i/16+1+1))
  rcases show i%16+k = 16 ∨ i%16+k = 17 by omega with e|e
  · rw [e,show (i+k)%16 = 0 by omega,facts.1]
  · rw [e,show (i+k)%16 = 1 by omega,facts.2.1]

theorem walk_info (v : Code) (i : Nat) :
    (walk v (i+1) = walk v i + 1 ∨ walk v (i+1) = walk v i - 1) ∧
    0 ≤ lane (walk v) i ∧
    (if i%16 < 8 then Below (walk v) i (i+1) else Below (walk v) (i+1) i) := by
  have h := steps (v (i/16)) (v (i/16+1)) ⟨i%16,by omega⟩
  simp only [stepCondition] at h
  rw [← at_offset v i 2 (by decide), ← at_offset v i 1 (by decide)] at h
  change (_ ∨ _) ∧ 0 ≤ lane (walk v) i ∧
    (if i%16 < 8 then (lane (walk v) i < lane (walk v) (i+1) ∨
        lane (walk v) i = lane (walk v) (i+1) ∧ lane (walk v) i % 2 = 0)
     else (lane (walk v) (i+1) < lane (walk v) i ∨
        lane (walk v) (i+1) = lane (walk v) i ∧ lane (walk v) (i+1) % 2 = 1)) at h
  refine ⟨h.1,h.2.1,?_⟩
  have m := h.2.2
  by_cases b : i%16 < 8
  · rw [if_pos b] at m ⊢
    exact m.imp_right fun ⟨e,a⟩ => ⟨e,.inl ⟨a,Nat.lt_succ_self _⟩⟩
  · rw [if_neg b] at m ⊢
    exact m.imp_right fun ⟨e,a⟩ => ⟨e,.inr ⟨a,Nat.lt_succ_self _⟩⟩

theorem marked (v : Code) (j : Nat) :
    lane (walk v) (16*j) = target (v j) := by
  unfold lane
  rw [at_offset v (16*j) 1 (by decide)]
  have d : 16*j/16 = j := by omega
  have r : 16*j%16 = 0 := by omega
  rw [walk,d,r]
  exact (reset _ _ 0).2.2

end ThreeRows.Marks
