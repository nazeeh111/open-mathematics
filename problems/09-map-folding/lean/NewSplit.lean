import RaySlot
import MinimumStack

/-! An arm that newly surrounds the moving block must surround the
first stationary target. Its opposite arm cannot cover another target. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}

variable {M P : SetN} {K n o u v : Nat} {w' : Order} {r z' : Bool}

theorem at_flank (k : K=low q.w j ∨ K=high q.w j+1)
    (a : i≤q.n) (b : j≤q.n) (h : inSlot q.w i K) : encl q.w i j := by
  unfold inSlot at h
  rw [slot.range] at h
  change low q.w i < K ∧ K ≤ high q.w i at h
  by_cases e : i=j
  · subst i;exfalso;omega
  have l := q.ok.order b
  rcases q.ok.lam a b e with g|g|g
  · unfold sep below at g;exfalso;omega
  · exact g
  unfold encl at g;exfalso;omega

theorem TargetSlot.old (w : q.TargetSlot P K) (f : q.Slice x s P)
    (z : sep q.w (q.h x) (q.out x)) (e : Edge q.n (x%2) i j)
    (d : sep q.w i j) (p : P k)
    (a : inSlot q.w i K) (b : encl q.w j (q.out k)) : False := by
  obtain ⟨l,u,r⟩ := w
  have t := f.strict u
  have y := f.strict p
  have h := at_flank r e.left t.bot.edge.right a
  have c := t.outer z
  have v := y.outer z
  have out (i : Nat) (m : i≤q.n) (r : ¬encl q.w i (q.out x)) (p : i≠q.out x)
      (a1 : encl q.w i (q.out l) ∨ encl q.w i (q.out k)) : ¬ encl q.w i (q.h l) := by
    have g : encl q.w (q.out x) i := by
      rcases a1 with a1|a1
      · exact ((q.ok.chain m t.top.edge.right a1 c).resolve_left p).resolve_left r
      exact ((q.ok.chain m t.top.edge.right a1 v).resolve_left p).resolve_left r
    exact fun h => z.exc t.ins (g.trans h)
  have h1 : ¬ encl q.w i (q.out k) := d.rev.exc b
  have h2 : ¬ encl q.w j (q.out l) := d.exc h
  have u1 := out i e.left (fun u => h1 (u.trans v))
    (fun m => h1 (m.symm ▸ v)) (.inl h)
  have u2 := out j e.right (fun u => h2 (u.trans c))
    (fun m => h2 (m.symm ▸ c)) (.inr b)
  have g := t.bot.edge.rev
  rw [← t.page] at g
  exact u2 (q.ok.mate_ray e g d h u1)

theorem Block.noMixed (m : q.Block P M) (f : q.Slice x s P)
    (z : sep q.w (q.h x) (q.out x)) (w : q.TargetSlot P K)
    (u : Place q.n q.w M K w') (g : Legal q.n w')
    (e : Edge q.n p i j) (d : Edge q.n p k l) (a : sep q.w i j)
    (a' : sep w' i j) (b : ¬M i) (c : M k)
    (r : encl w' i k) (t : encl w' j l) : False := by
  have h := (u.encl g e.left d.left b c).mp r
  have v : ¬M l := by
    intro n
    exact a'.exc ((u.encl g e.left d.right b n).mpr h) t
  have o : ¬M j := fun m => v (u.contained g e.right d.right m t)
  obtain ⟨p1,_,q1⟩ := m.cross d c v
  have y := (u.same q.ok g e.right d.right (iff_of_false o v)).mp t
  have b1 := (f.strict p1).page.trans d.page.symm
  rw [← b1] at e
  exact w.old f z e a p1 h (by rwa [q1])

theorem Block.noGain (m : q.Block P M) (f : q.Slice x s P)
    (z : sep q.w (q.h x) (q.out x)) (w : q.TargetSlot P K)
    (u : Place q.n q.w M K w') (g : Legal q.n w')
    (e : Edge q.n p i j) (d : Edge q.n p k l) (a : sep q.w i j)
    (a' : sep w' i j) (r : encl w' i k) (t : encl w' j l) : encl q.w i k := by
  have c : M i ↔ M k :=
    ⟨fun b => u.contained g e.left d.left b r,fun y => Classical.byContradiction fun b =>
      m.noMixed f z w u g e d a a' b y r t⟩
  exact (u.same q.ok g e.left d.left c).mp r

theorem Block.noSplits (m : q.Block P M) (f : q.Slice x s P)
    (z : sep q.w (q.h x) (q.out x)) (w : q.TargetSlot P K)
    (u : Place q.n q.w M K w') (g : Legal q.n w') (a : Same q.n q.w w')
    (i j : Nat) (l : i<q.n) (v : j<q.n) (h : folded w' i j) : folded q.w i j := by
  have y := (a.ray q.ok g l).mp h.1
  have e := forward l
  have d := forward v
  rw [h.2.1] at e
  have b := h.1
  refine ⟨y,h.2.1,?_⟩
  rcases h.2.2 with ⟨r,s⟩|⟨r,s⟩
  · exact .inl ⟨m.noGain f z w u g e d y b r s,m.noGain f z w u g e.rev d.rev (sep.rev y) (sep.rev b) s r⟩
  exact .inr ⟨m.noGain f z w u g e d.rev y b r s,m.noGain f z w u g e.rev d (sep.rev y) (sep.rev b) s r⟩

#print axioms Block.noSplits

end Zone
end

end Ribbon
