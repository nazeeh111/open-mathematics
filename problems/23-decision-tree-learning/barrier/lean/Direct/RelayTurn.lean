import Direct.RelayLive

/-! Charging a whole prefix of requests by a single changed reply. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

open Direct.Pilot

variable {I : Type} [DecidableEq I] {C x y z : I → Bool}
  {t : Test I} {a i : I}

/-- Turning one partner activates a giant. The last position charged
on this extension is irrelevant to the argument. -/
theorem turn (h : t.run x ≠ t.run y)
    (other : ∀ k, k ≠ a → x k = y k) (same : ∀ k, k ≠ i → y k = z k)
    (trigger : t.run y ≠ t.run z) : a ∈ t.seen x ∧ i ∈ t.seen y :=
  ⟨Test.forced h other,Test.forced trigger same⟩

/-- Up to and including the first test of a, changing a preserves the
probes themselves. -/
def through (a : I) : Test I → (I → Bool) → Finset I
  | .stop _, _ => ∅
  | .ask j _ u, v => if j = a then {j} else insert j (through a (u (v j)) v)

theorem receipt (other : ∀ k, k ≠ a → x k = y k) :
    through a t x ⊆ t.seen y := by
  induction t with
  | stop v => simp [through]
  | ask j b u ih =>
    rw [through,Test.seen]
    by_cases e : j = a
    · rw [if_pos e];simp
    rw [if_neg e,other j e]
    exact insert_subset_insert j (ih (y j))

theorem order_pair (u : a ∈ t.seen x) (v : i ∈ t.seen x) :
    a ∈ through i t x ∨ i ∈ through a t x := by
  induction t with
  | stop b => simp [Test.seen] at u
  | ask j b w ih =>
    rw [through,through]
    by_cases m : j = i
    · right
      subst j
      split <;> simp
    by_cases n : j = a
    · left
      subst j
      split <;> simp
    rw [if_neg m,if_neg n]
    rw [Test.seen] at u v
    obtain h|h := ih (x j) ((mem_insert.mp u).resolve_left (Ne.symm n))
      ((mem_insert.mp v).resolve_left (Ne.symm m))
    · exact Or.inl (mem_insert_of_mem h)
    exact Or.inr (mem_insert_of_mem h)

end Direct.Relay
