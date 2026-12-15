import Direct.BatchMass

/-! Separate statement of the finite batch theorem on the original
binary inputs. All code lengths are fixed, without a width assumption
on the permutations or an existence premise on the encodings. -/

open Direct Direct.Pivots Direct.Slots Direct.Batch Direct.Graphs
open Finset UniformBarrier
open scoped Classical

namespace CheckGate

set_option synthInstance.maxSize 7000
set_option maxHeartbeats 2000000

def Clear (m h b d : ℕ) (J : Type) (x : Input (Wire m h b d J)) : Prop :=
  ∀ j, ∃ i ∈ (signalsBlock m h b d J).observe j, x i = false

def Claim (a h : ℕ) : Prop :=
  let m := 2^a
  let b := m+m+(a+1)
  let d := a+1+a
  let w := 6*(m+m)
  ∃ (r : Rank m) (e : Codes m b d),
    (∀ z : Term m, (watch r z).card ≤ w) ∧
    (∀ (J : Type) (x : Input (Wire m h b d J)) (u v : Owner m),
      reads r e x u → reads r e x v → u = v) ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J]
      (C : Finset (Input (Wire m h b d J))) (S : Finset (Wire m h b d J)),
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, (fun i => (x i ^^ y i) ^^ z i) ∈ C) →
      (∀ x : Input (Wire m h b d J), ∃! y, y ∈ C ∧ ∀ i ∉ S, y i = x i) →
      ∀ live : Finset (Owner m), 2*S.card < live.card →
        (C.filter (Clear m h b d J)).card ≤
          (C.filter fun x => ∃ u ∈ live, reads r e x u).card * 2^(b+d+w*(2*h))

theorem accepted (a h : ℕ) : Claim a h := by
  let m := 2^a
  have eq : m+m = 2^(a+1) := by rw [pow_succ]; exact (Nat.mul_two m).symm
  have cap : (m+m)*2^(m+m) ≤ 2^(m+m+(a+1)) := by
    rw [pow_add 2 (m+m) (a+1),← eq,mul_comm]
  have name : (m+m)*m ≤ 2^(a+1+a) := by
    rw [pow_add,← eq]
  exact Direct.Batch.realized (Nat.pow_pos (by decide : 0 < 2)) cap name h

#print axioms accepted
#print axioms Direct.Batch.realized
#print axioms Direct.Batch.force_owner
#print axioms Direct.Rankings.short
#print axioms Direct.Pivots.refine_affine
#print axioms Direct.Pivots.exceptional
#print axioms Direct.Pivots.refine_bound

end CheckGate
