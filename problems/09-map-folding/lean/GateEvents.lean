import GateLabels

/-! Count the directions shared by two visits. Grouping by vertices or
by edges gives the same parity for each prescribed label. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}


def tag (q : Zone) (L : Label) (x : Nat) := flag (q.label x=L)

def stamp (q : Zone) (L : Label) (i j k l x : Nat) :=
  (q.tag L x && q.back i j x && q.back k l x) ^^
  (q.tag L (q.parent x) && q.down i j x && q.down k l x)

theorem stamp_match (v : q.visit i j) (r : q.visit k l) (L : Label) (e : q.pair x y) :
    q.stamp L i j k l x=q.stamp L i j k l y := by
  obtain ⟨a,b⟩ := (matchPair e v).2.2
  obtain ⟨c,d⟩ := (matchPair e r).2.2
  unfold stamp tag
  rw [a,b,c,d]
  cases m : q.twist x y with
  | false =>
    obtain ⟨g,h⟩ := straightLabel e m
    rw [g,h];rfl
  | true =>
    obtain ⟨g,h⟩ := crossedLabel e m
    rw [g,h]
    exact Bool.xor_comm _ _

theorem stamp_alone (v : q.visit i j) (r : q.visit k l) (L : Label) (g : q.gate x)
    (u : ¬∃ y, q.pair x y) : q.stamp L i j k l x=false := by
  unfold stamp tag
  rw [aloneLabel g u,(unpaired g u v).2,(unpaired g u r).2,Bool.xor_self]

theorem stamp_zero (v : q.visit i j) (r : q.visit k l) (L : Label) :
    parity (fun x => flag (q.gate x) && q.stamp L i j k l x) q.n=false := by
  apply parity.pairs q.pair (fun _ _ e => e.rev) (fun _ _ e => e.ne)
    (fun _ _ _ a b => a.unique b)
  intro x _ e
  rw [Bool.and_eq_true,yes] at e
  by_cases u : ∃ y, q.pair x y
  · obtain ⟨y,u⟩ := u
    exact ⟨y,u.rev.gate.lt,u,by rw [Bool.and_eq_true,yes,← stamp_match v r L u];exact ⟨u.rev.gate,e.2⟩⟩
  have a := stamp_alone v r L e.1 u
  exact False.elim (Bool.false_ne_true (a.symm.trans e.2))

def both (q : Zone) (i j k l x : Nat) := q.down i j x && q.down k l x
def arms (q : Zone) (i j k l x : Nat) :=
  parity (fun y => flag (q.child x y) && q.both i j k l y) q.n
def rear (q : Zone) (i j k l x : Nat) := flag (q.gate x) && q.back i j x && q.back k l x
def event (q : Zone) (i j k l x : Nat) := q.rear i j k l x ^^ q.arms i j k l x

theorem gather (q : Zone) (L : Label) (i j k l : Nat) :
    parity (fun x => q.tag L x && q.arms i j k l x) (q.n+1) =
    parity (fun y => flag (q.gate y) && (q.tag L (q.parent y) && q.both i j k l y)) q.n := by
  let A := fun x y => q.tag L x && (flag (q.child x y) && q.both i j k l y)
  refine parity.row A _ _ ?_ ?_
  · intro x _
    exact parity.mul _ _ _
  intro y _
  by_cases g : q.gate y
  · have t : q.parent y<q.n+1 := by
      rcases (toParent g).vert with a|a
      · omega
      have := a.lt;omega
    rw [parity.single (f:=fun x => A x y) t]
    · unfold A;rw [yes.mpr g,yes.mpr (toParent g),Bool.true_and,Bool.true_and]
    intro x _ d
    have a : ¬q.child x y := fun z => d z.2.symm
    simp [A,no.mpr a]
  rw [no.mpr g,Bool.false_and]
  apply parity.zero
  intro x _
  have a : ¬q.child x y := fun z => g z.1
  simp [A,no.mpr a]

theorem event_even (v : q.visit i j) (r : q.visit k l) (L : Label) :
    parity (fun x => q.tag L x && q.event i j k l x) (q.n+1) = false := by
  simp only [event,Bool.and_xor_distrib_left,parity.add]
  rw [gather]
  have e : q.rear i j k l q.n=false := by simp [rear,no.mpr q.noRoot]
  rw [parity,e,Bool.and_false,Bool.xor_false,← parity.add]
  refine Eq.trans (parity.congr ?_) (stamp_zero v r L)
  intro x _
  unfold stamp rear both
  rw [Bool.and_xor_distrib_left]
  simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem repeat_event (v : q.visit i j) (r : q.visit k l) (g : q.gate x)
    (e : q.event i j k l x=true) :
    ∃ y, y≤q.n ∧ y≠x ∧ q.label y=q.label x ∧ q.event i j k l y=true := by
  apply Classical.byContradiction
  intro h
  have d := event_even v r (q.label x)
  have t : ∀ y, y<q.n+1 → ((q.tag (q.label x) y && q.event i j k l y)=true ↔ y=x) := by
    intro y m
    rw [Bool.and_eq_true,tag,yes]
    exact ⟨fun z => Classical.byContradiction fun f => h ⟨y,by omega,f,z⟩,
      fun z => by subst y;exact ⟨rfl,e⟩⟩
  have u := parity.one (Nat.lt_succ_of_lt g.lt) t
  exact Bool.false_ne_true (d.symm.trans u)

#print axioms repeat_event

end Zone
end

end Ribbon
