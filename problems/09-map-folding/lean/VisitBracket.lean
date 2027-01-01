import ChooseFlank

/-! Parity forbids a visit spanning both sides of the chosen child.
This is the step that turns two escaping visits into a shared direction. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}


def cmp (q : Zone) (i k : Nat) := belowGate q.B q.w false false i k

theorem compare_pair (u : q.pair i j) (v : q.pair k l)
    (d : i≠k) (e : i≠l) (f : j≠k) (g : j≠l) :
    (q.cmp i k ^^ q.cmp j k) = (q.cmp i l ^^ q.cmp j l) := by
  rcases u with u|u <;> rcases v with v|v
  · exact u.parity v q.ok q.band d false false
  · exact (u.parity v q.ok q.band e false false).symm
  · rw [Bool.xor_comm (q.cmp i k),Bool.xor_comm (q.cmp i l)]
    exact u.parity v q.ok q.band f false false
  rw [Bool.xor_comm (q.cmp i k),Bool.xor_comm (q.cmp i l)]
  exact (u.parity v q.ok q.band g false false).symm

theorem parent_compare (u : q.above x k) (v : q.above x l)
    (g : q.gate j) (d : ¬q.above x j) : q.cmp j k=q.cmp j l := by
  have e := u.page
  have r := v.page
  unfold cmp belowGate
  rw [← e,← r]
  apply onPage.compare
  intro h
  have a : ¬under q.w (q.h x) (q.w (q.h j) false) :=
    fun t => d ⟨u.top,g,h.symm,(q.ok.inside u.top.edge.left g.edge.left false).mp t⟩
  have y := (q.ok.inside u.top.edge.left u.bot.edge.left false).mpr u.ins
  have z := (q.ok.inside v.top.edge.left v.bot.edge.left false).mpr v.ins
  unfold under mid at a y z
  rw [eqflag]
  change (q.w (q.h j) false < q.w (q.h k) false ↔ q.w (q.h j) false < q.w (q.h l) false)
  simp only [Zone.h] at *
  omega

theorem cmp_side (a : i%2=k%2) (p : q.flank s k i) : q.cmp i k=(!s) := by
  have u := wall_bounds q.w (q.h i) false
  have v := wall_bounds q.w (q.h k) false
  unfold cmp belowGate onPage
  rw [if_pos a]
  cases s
  · change below q.w (q.h i) (q.h k) at p
    change flag (q.w (q.h i) false < q.w (q.h k) false) = true
    rw [yes];unfold below at p;omega
  change below q.w (q.h k) (q.h i) at p
  change flag (q.w (q.h i) false < q.w (q.h k) false) = false
  rw [no];unfold below at p;omega

theorem bracket (u : q.pair i j) (v : q.pair k l)
    (ci : q.weak c i) (xi : q.above x i) (xj : ¬q.above x j)
    (a : q.above x k) (b : q.above x l)
    (m : q.flank s k c) (n : q.flank (!s) l c) : False := by
  have s1 := m.after ci
  have s2 := n.after ci
  have d : i≠k := fun z => s1.out (.inl z)
  have e : i≠l := fun z => s2.out (.inl z)
  have r := compare_pair u v d e (fun z => xj (z.symm ▸ a)) (fun z => xj (z.symm ▸ b))
  rw [parent_compare a b u.rev.gate xj,
    cmp_side (xi.page.symm.trans a.page) s1,cmp_side (xi.page.symm.trans b.page) s2] at r
  cases s <;> cases d : q.cmp j l <;> simp [d] at r

theorem cause_choices (g : q.gate x) (h : q.branch x) (e : q.Escapes x) :
    ∃ i j k l c, q.pair i j ∧ q.pair k l ∧ q.child x c ∧
      q.weak c i ∧ ¬q.above x j ∧ q.above x k ∧ ¬q.weak c k ∧
      (¬q.above x l ∨ q.weak c l) := by
  obtain ⟨i,j,c,r,u,ci,xj⟩ := cause_start g h e
  obtain ⟨s,t⟩ := choose_slice g h u
  obtain ⟨k,l,w,⟨a,b⟩,d⟩ := e s _ t
  refine ⟨i,j,k,l,c,r,w,u,ci,xj,a,b.out,?_⟩
  by_cases y : q.above x l
  · rcases u.classify y s with m|m|m
    · exact False.elim (d ⟨y,m⟩)
    · exact .inr m
    exact False.elim (bracket r w ci ((u.edge g).through ci) xj a y b m)
  exact .inl y

#print axioms cause_choices

end Zone
end

end Ribbon
