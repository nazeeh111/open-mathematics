import GateEvents

/-! Only a branching gate, or a root with at least three directions,
can contribute an event. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}


theorem child_reach (e : q.gate i) (x : Nat) :
    parity (fun j => flag (q.child x j) && flag (q.weak j i)) q.n =
      flag (x=q.n ∨ q.above x i) := by
  by_cases h : x=q.n ∨ q.above x i
  · obtain ⟨k,b,c⟩ := child_exists e h
    rw [yes.mpr h]
    apply parity.one b.1.lt
    intro j _
    rw [Bool.and_eq_true,yes,yes]
    exact ⟨fun z => z.1.only b z.2 c, fun t => t.symm ▸ And.intro b c⟩
  rw [no.mpr h]
  apply parity.zero
  intro j _
  apply Bool.eq_false_iff.mpr
  unfold Ne
  rw [Bool.and_eq_true,yes,yes]
  intro z
  have d : x≠q.n := fun t => h (.inl t)
  exact h (.inr ((z.1.narrow d).through z.2))

theorem children_sum (v : q.visit i j) (x : Nat) :
    parity (fun z => flag (q.child x z) && q.down i j z) q.n = q.back i j x := by
  simp only [down,Bool.and_xor_distrib_left,parity.add,child_reach (q:=q) v.left,
    child_reach (q:=q) v.right,back]
  by_cases d : x=q.n
  · subst x
    simp [flag,q.rootAbove]
  simp [d]

theorem branch_of_event (v : q.visit i j) (r : q.visit k l) (e : q.event i j k l x=true) :
    q.branch x := by
  by_cases a : ∃ y, q.child x y
  · obtain ⟨y,g⟩ := a
    by_cases s : ∃ z, q.child x z ∧ y≠z
    · obtain ⟨z,c,d⟩ := s
      exact ⟨y,z,g,c,d⟩
    have u (f : Nat → Bool) :
        parity (fun z => flag (q.child x z) && f z) q.n=f y := by
      rw [parity.single (f:=fun z => flag (q.child x z) && f z) g.1.lt]
      · rw [yes.mpr g,Bool.true_and]
      intro z _ d
      have m : ¬ q.child x z := fun c => s ⟨z,c,Ne.symm d⟩
      rw [no.mpr m];rfl
    have b := children_sum v x
    have c := children_sum r x
    rw [u] at b c
    unfold event rear arms at e
    rw [u,both,b,c] at e
    rcases g.vert with h|h
    · subst x
      simp [back,flag,q.rootAbove] at e
    simp [yes.mpr h] at e
  have u (f : Nat → Bool) :
      parity (fun z => flag (q.child x z) && f z) q.n=false := by
    apply parity.zero
    intro z _
    have d : ¬q.child x z := fun t => a ⟨z,t⟩
    rw [no.mpr d];rfl
  have b := children_sum v x
  rw [u] at b
  unfold event rear arms at e
  simp [u,← b] at e

theorem root_two (v : q.visit i j) (r : q.visit k l)
    (m : ∀ x y z, q.child q.n x → q.child q.n y → q.child q.n z → x=y ∨ x=z ∨ y=z) :
    q.event i j k l q.n=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨x,y,a,b,d⟩ := branch_of_event v r e
  have u (f : Nat → Bool) :
      parity (fun z => flag (q.child q.n z) && f z) q.n=(f x ^^ f y) := by
    let s := fun (t z : Nat) => flag (t=z) && f t
    have c (t : Nat) (h : q.child q.n t) : parity (s t) q.n=f t := by
      rw [parity.single (f:=s t) h.1.lt]
      · unfold s;rw [yes.mpr (Eq.refl _),Bool.true_and]
      intro z _ l
      unfold s
      rw [no.mpr (Ne.symm l)];rfl
    rw [← c x a,← c y b,← parity.add]
    apply parity.congr
    intro z _
    unfold s
    by_cases g : x=z
    · subst z;simp [yes.mpr a,no.mpr (Ne.symm d),flag,d,Ne.symm d,a]
    by_cases h : y=z
    · subst z;simp [flag,b,d]
    have t : ¬q.child q.n z := fun c => (m x y z a b c).elim d (fun v => v.elim g h)
    simp [flag,t,g,h]
  have hh {a b : Nat} (z : q.visit a b) : q.down a b x=q.down a b y := by
    have j := children_sum z q.n
    rw [u,back,no.mpr (q.rootAbove a),no.mpr (q.rootAbove b),Bool.xor_self,eqbit] at j
    exact j
  unfold event rear arms at e
  rw [u,both,both,hh v,hh r,Bool.xor_self,no.mpr q.noRoot] at e
  simp at e

theorem noFork (g : q.gate x) (a : ∀ y, q.weak x y → ¬q.branch y)
    (s : q.above x i) (t : q.above x j) : q.weak i j ∨ q.weak j i := by
  let P := fun y => q.weak x y ∧ q.weak y i ∧ q.weak y j
  have start : P x := ⟨.inl rfl,s.wk,t.wk⟩
  obtain ⟨y,⟨z,b,c⟩,u⟩ := minBy (P:=P) q.extent ⟨x,start⟩
  have gy : q.gate y := z.elim (fun m => m ▸ g) above.bot
  rcases b with rfl|b
  · exact .inl c
  rcases c with rfl|c
  · exact .inr b.wk
  obtain ⟨p,v,w⟩ := child_exists s.bot (Or.inr b)
  obtain ⟨k,d,e⟩ := child_exists t.bot (Or.inr c)
  have h : p=k := Classical.byContradiction (fun l => a y z ⟨p,k,v,d,l⟩)
  subst k
  have j := v.edge gy
  exact False.elim (Nat.not_lt_of_le (u _ ⟨(z.through j).wk,w,e⟩) j.size)

#print axioms branch_of_event
#print axioms root_two

end Zone
end

end Ribbon
