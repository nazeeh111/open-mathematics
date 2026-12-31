import CrossClear

/-! An extreme slice contains descendants in rank order all the way
to one end. It suffices to split each nonempty extreme slice by a visit. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}


def precedes (q : Zone) (i j : Nat) := below q.w (q.h i) (q.h j)
def flank (q : Zone) (s : Bool) (i j : Nat) :=
  if s then q.precedes i j else q.precedes j i

structure Slice (q : Zone) (x : Nat) (s : Bool) (P : SetN) : Prop where
  exists1 : ∃ i, P i
  strict : ∀ {i}, P i → q.above x i
  side : ∀ i j, P i → q.above x j → ¬P j → q.flank s i j

def Escapes (q : Zone) (x : Nat) := ∀ s P, q.Slice x s P →
  ∃ i j, q.pair i j ∧ P i ∧ ¬ P j

theorem all_slice (g : q.gate x) (h : q.branch x) (s : Bool) :
    q.Slice x s (q.above x) := by
  obtain ⟨i,_,u,_⟩ := h
  exact ⟨⟨i,u.edge g⟩,fun d => d,fun _ _ _ a b => False.elim (b a)⟩

theorem child.separate (g : q.gate x) (a : q.child x i) (b : q.child x j) (d : i≠j) :
    q.precedes i j ∨ q.precedes j i := by
  have e := (a.edge g).page.symm.trans (b.edge g).page
  rcases q.ok.lam a.1.edge.left b.1.edge.left (distinct a.1 b.1 e d) with f|f|f
  · exact f
  · exact False.elim (a.sib b ⟨a.1,b.1,e,f⟩)
  exact False.elim (b.sib a ⟨b.1,a.1,e.symm,f⟩)

theorem flank.reverse (a : q.flank s i j) : q.flank (!s) j i := by
  cases s <;> exact a
theorem flank.before (a : q.flank s i j) (d : q.weak i k) : q.flank s k j := by
  rcases d with rfl|d
  · exact a
  have u := d.ins
  unfold encl at u
  cases s <;> simp only [flank,precedes,below,Bool.false_eq_true,if_false,if_true] at a ⊢ <;> omega
theorem flank.after (a : q.flank s i j) (d : q.weak j k) : q.flank s i k := by
  have t := (a.reverse.before d).reverse
  rwa [Bool.not_not] at t
theorem flank.out (a : q.flank s i j) : ¬q.weak j i := by
  have d : sep q.w (q.h i) (q.h j) := by cases s;exact .inr a;exact .inl a
  rintro (rfl|u)
  · exact d.ne rfl
  exact d.rev.out u.ins

theorem flank.irrefl (q : Zone) (s : Bool) (i : Nat) : ¬q.flank s i i :=
  fun h => h.out (.inl rfl)

theorem flank.trans (a : q.flank s i j) (d : q.flank s j k) : q.flank s i k := by
  have w := wall_bounds q.w (q.h j) false
  cases s <;> simp only [flank,precedes,below,Bool.false_eq_true,if_false,if_true] at a d ⊢ <;> omega

theorem child.classify (u : q.child x c) (v : q.above x i) (s : Bool) :
    q.flank s i c ∨ q.weak c i ∨ q.flank (!s) i c := by
  obtain ⟨a,l,w⟩ := child_exists v.bot (.inr v)
  by_cases n : a=c
  · subst a;exact .inr (.inl w)
  rcases l.separate v.top u n with z|z
  · have d : q.flank true i c := (show q.flank true a c from z).before w
    cases s;exact .inr (.inr d);exact .inl d
  have d : q.flank false i c := (show q.flank false a c from z).before w
  cases s;exact .inl d;exact .inr (.inr d)

theorem choose_slice (g : q.gate x) (h : q.branch x) (u : q.child x c) :
    ∃ s, q.Slice x s (fun k => q.above x k ∧ q.flank s k c) := by
  obtain ⟨i,j,a,b,d⟩ := h
  have v : ∃ y, q.child x y ∧ y≠c := by
    by_cases z : i=c
    · exact ⟨j,b,z ▸ Ne.symm d⟩
    exact ⟨i,a,z⟩
  obtain ⟨y,b,f⟩ := v
  have k : ∃ s, q.flank s y c :=
    (b.separate g u f).elim (fun z => ⟨true,z⟩) (fun z => ⟨false,z⟩)
  obtain ⟨s,r⟩ := k
  refine ⟨s,⟨y,b.edge g,r⟩,fun z => z.1,?_⟩
  intro i j p v n
  rcases u.classify v s with z|z|z
  · exact False.elim (n ⟨v,z⟩)
  · exact p.2.after z
  have t := z.reverse
  rw [Bool.not_not] at t
  exact p.2.trans t

theorem cause_start (g : q.gate x) (h : q.branch x) (e : q.Escapes x) :
    ∃ i j c, q.pair i j ∧ q.child x c ∧ q.weak c i ∧ ¬q.above x j := by
  obtain ⟨i,j,r,v,w⟩ := e _ _ (all_slice g h true)
  obtain ⟨c,a,b⟩ := child_exists r.gate (.inr v)
  exact ⟨i,j,c,r,a,b,w⟩

#print axioms cause_start

end Zone
end

end Ribbon
