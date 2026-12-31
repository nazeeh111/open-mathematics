import CrossTravel

/-! Event repetition and the singleton lemma force a chain at every
crossing. Taking the same cut at the top avoids a separate descent. -/
namespace Ribbon

noncomputable section
open Classical Zone
namespace Cut
namespace Two
variable {t : Two} {b : Bool} {i j k x y z : Nat}


theorem singlePotential (a : t.clearOutside) (e : t.H i) :
    t.possible (fun j => flag (i=j)) := by
  let q := t.zone false
  let P := fun k j => flag (q.child i k) && t.D k j
  have s (k : Nat) (_ : k<t.n) : t.possible (P k) := by
    by_cases d : q.child i k
    · exact (every a k).congr (fun j _ => by simp [P,d,flag])
    exact (Potential.zero ..).congr (fun j _ => by simp [P,d,flag])
  apply ((every a i).add (Potential.sum P s)).congr
  intro j h
  have g : q.gate j := h.1.1
  have d : parity (fun k => P k j) t.n=flag (q.above i j) := by
    have v := child_reach g i
    have n : i≠q.n := Nat.ne_of_lt e.1.1.lt
    rw [or_iff_right n] at v
    rw [← v]
    apply parity.congr
    intro k _
    by_cases b : q.child i k
    · unfold P
      rw [weak_value (b:=false) a b.1 h]
    unfold P;rw [no.mpr b,Bool.false_and,Bool.false_and]
  change (t.D i j ^^ parity (fun k => P k j) t.n) = flag (i=j)
  rw [d,weak_value (b:=false) a e.1.1 h,weak_flag]
  change ((flag (q.above i j) ^^ flag (i=j)) ^^ flag (q.above i j)) = _
  cases flag (q.above i j) <;> cases flag (i=j) <;> rfl

def ActiveBranch (q : Zone) (i : Nat) :=
  ∃ x y k l, q.visit x y ∧ q.visit k l ∧ q.event x y k l i=true

theorem without_branch (a : t.clearOutside)
    (ev : ∀ b i, t.cross i → (t.zone b).branch i → ActiveBranch (t.zone b) i)
    (x : Nat) : ¬ t.H x := by
  intro u
  obtain ⟨i,g,b,d,f⟩ := singleton (n:=t.n) (H:=t.H) (v:=t.labels) (o:=blank)
    (fun _ p => lt p.1) ⟨x,u⟩ (fun _ => singlePotential a)
  obtain ⟨j,k,l,r,v,w,s⟩ := ev b i g.1 (branching g.1 g.2 b)
  obtain ⟨y,_,n,z,p⟩ := repeat_event v w (gate g.1 b) s
  have h := branch_of_event v w p
  have gy : (t.zone b).gate y := by
    obtain ⟨t1,_,c,_⟩ := h
    rcases c.vert with c|c
    · rw [c,root_label] at z
      exact False.elim (d z.symm)
    exact c
  have cr : t.cross y := Classical.byContradiction fun off => a b y y gy off (.inl rfl) h
  exact n (f y ⟨cr,branching cr h false⟩ z).symm

def Linear (n : Nat) (w : Order) (p : Nat) := ∀ i j, i<n → j<n →
    split w p i → split w p j → i=j ∨ split w i j ∨ split w j i

theorem chain_of_events (a : t.clearOutside)
    (ev : ∀ b i, t.cross i → (t.zone b).branch i → ActiveBranch (t.zone b) i)
    (g : t.cross x) : Linear t.n t.w x := by
  intro i j l m s u
  have v := up g l s false
  have w := up g m u false
  have nb (y : Nat) (h : (t.zone false).weak x y) : ¬ (t.zone false).branch y := by
    have c : t.cross y := h.elim (fun e => e ▸ g) (fun z => (desc g z).1)
    exact fun e => without_branch a ev _ ⟨c,e⟩
  rcases noFork g.1 nb v w with (z|z)|(z|z)
  · exact .inl z
  · exact .inr (.inl (desc (desc g v).1 z).2)
  · exact .inl z.symm
  exact .inr (.inr (desc (desc g w).1 z).2)

#print axioms chain_of_events

end Two
end Cut
end

end Ribbon
