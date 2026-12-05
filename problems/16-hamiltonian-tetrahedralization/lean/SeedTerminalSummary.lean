import SeedTerminalProfiles

namespace SeedTerminal
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem SpanningPath.symm {g : Graph} {s t : Nat} {x : Nat → Bool}
    (h : SpanningPath g s t x) : SpanningPath g t s x := by
  refine ⟨Ne.symm h.distinct, ?_, h.connected⟩
  intro v hv
  simpa only [Bool.or_comm] using h.degrees v hv

/-- Indices here refer to the consecutive order inside the first 41-facet site.
    The second copy has precisely the same adjacency. -/
def blocked : List Nat := [1,2,3,11,13,14,15,16,19,20,21,24,27,28,34,37,40]

theorem blocked_from_19 (e : Nat) (he : e ∈ blocked) (x : Nat → Bool) :
    ¬ SpanningPath terminal 19 e x := by
  simp [blocked] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
  all_goals first
    | exact fun h => h.distinct rfl
    | exact terminal_21_1 x
    | exact terminal_21_2 x
    | exact terminal_21_3 x
    | exact terminal_21_12 x
    | exact terminal_21_14 x
    | exact terminal_21_15 x
    | exact terminal_21_16 x
    | exact terminal_21_18 x
    | exact terminal_21_22 x
    | exact terminal_21_23 x
    | exact terminal_21_27 x
    | exact terminal_21_30 x
    | exact terminal_21_31 x
    | exact terminal_21_37 x
    | exact terminal_21_40 x
    | exact terminal_21_43 x

theorem terminal_no_transit (a b : Nat) (ha : a ∈ [13,16,19]) (hb : b ∈ [13,16,19])
    (x : Nat → Bool) : ¬ SpanningPath terminal a b x := by
  simp at ha hb
  rcases ha with h|h|h <;> subst a <;> rcases hb with h|h|h <;> subst b <;> intro path
  all_goals first
    | exact path.distinct rfl
    | exact terminal_14_18 x path
    | exact terminal_14_18 x path.symm
    | exact terminal_21_14 x path
    | exact terminal_21_14 x path.symm
    | exact terminal_21_18 x path
    | exact terminal_21_18 x path.symm

theorem transit_pair_forced (a b : Nat) (ha : a ∈ [15,20,21]) (hb : b ∈ [15,20,21])
    (x : Nat → Bool) (h : SpanningPath transit a b x) :
    (a = 15 ∧ b = 20) ∨ (a = 20 ∧ b = 15) := by
  simp at ha hb
  rcases ha with ha|ha|ha <;> subst a <;> rcases hb with hb|hb|hb <;> subst b
  all_goals first
    | exact False.elim (h.distinct rfl)
    | exact False.elim (transit_15_22 x h)
    | exact False.elim (transit_15_22 x h.symm)
    | exact False.elim (transit_21_22 x h)
    | exact False.elim (transit_21_22 x h.symm)
    | decide

theorem second_terminal_identical : terminal = siteGraph 1 := by decide
theorem second_transit_identical : transit = siteGraph 3 := by decide

/-- Locate cut ports by their shared true edge with a triangle outside the site. -/
def portsAt (first size : Nat) : List Nat :=
  let inside := (seedFacets.drop first).take size
  let outside := seedFacets.take first ++ seedFacets.drop (first+size)
  inside.zipIdx.filterMap fun (a,i) =>
    if outside.any (fun b => (a.filter b.contains).length == 2) then some i else none

theorem actual_seed_ports :
    portsAt 0 41 = [13,16,19] ∧ portsAt 41 41 = [13,16,19] ∧
    portsAt 82 23 = [15,20,21] ∧ portsAt 105 23 = [15,20,21] := by decide

example : replay [[(0,true)],[(0,false)]] [([], [0,1])] = true := by decide
example : replay [[(0,true)],[(0,false)]] [([], [0,0])] = false := by decide

#print axioms blocked_from_19
#print axioms terminal_no_transit
#print axioms transit_pair_forced
end SeedTerminal
