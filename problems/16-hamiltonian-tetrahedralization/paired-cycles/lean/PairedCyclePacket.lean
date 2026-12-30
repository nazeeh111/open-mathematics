import PairedCycleDefs

/-! Bridge from counting consecutive sign changes to the packet projections. -/

namespace PairedCycles

def changes (a b c d e : Bool) : Nat :=
  (if a = b then 0 else 1) + (if b = c then 0 else 1) +
  (if c = d then 0 else 1) + (if d = e then 0 else 1)

private instance (a b c : Bool) : Decidable (Between a b c) := by
  unfold Between
  infer_instance

private instance (a b c d e : Bool) : Decidable (SingleChange a b c d e) :=
  decidable_of_iff
    (Between a b c ∧ Between a b d ∧ Between a b e ∧
     Between a c d ∧ Between a c e ∧ Between a d e ∧
     Between b c d ∧ Between b c e ∧ Between b d e ∧ Between c d e)
    ⟨fun ⟨p,q,r,s,t,u,v,x,y,z⟩ => ⟨p,q,r,s,t,u,v,x,y,z⟩,
     fun h => ⟨h.p012,h.p013,h.p014,h.p023,h.p024,h.p034,
               h.p123,h.p124,h.p134,h.p234⟩⟩

/-- Check all 32 binary packets, not just those used in a decision tree. -/
theorem single_iff (a b c d e : Bool) :
    SingleChange a b c d e ↔ changes a b c d e ≤ 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

/-- Literally the condition that each sorted five-set gives a list
of five signs with at most one change. -/
def AtMostOne (m : Nat) (w : Word) : Prop :=
  ∀ a b c d e : Nat, a < b → b < c → c < d → d < e → e < m →
    changes (w a b c d) (w a b c e) (w a b d e) (w a c d e) (w b c d e) ≤ 1

theorem packet_iff (m : Nat) (w : Word) : Packet m w ↔ AtMostOne m w :=
  ⟨fun h a b c d e ab bc cd de bound =>
       (single_iff ..).mp (h a b c d e ab bc cd de bound),
   fun h a b c d e ab bc cd de bound =>
       (single_iff ..).mpr (h a b c d e ab bc cd de bound)⟩

end PairedCycles
