import SlotOrder

/-! Two local checks certify a block move. Old comparisons with every
stationary mate are unchanged. Stationary links see the same chamber. -/
namespace Ribbon

noncomputable section
open Classical
variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN} {s t : Bool}

variable {M P : SetN} {w' : Order} {K : Nat} {r u' : Bool}

structure Safe (n : Nat) (w : Order) (M : SetN) (K : Nat) : Prop where
  side : ∀ {p i j k}, Edge n p i j → M i → ¬M j → k≤n → M k →
    ∀ s t, (w j s < K ↔ w j s < w k t)
  chamber : ∀ {p i j k l}, Edge n p i j → M i → ¬M j →
    Edge n p k l → ¬M k → ¬M l → ∀ s t, slot (w k s) (w l s) K ↔ mid (w k s) (w l s) (w j t)

theorem Safe.compare (f : Safe n w M K) (h : Legal n w) (e : Place n w M K w')
    (d : Edge n p i j) (u : M i) (a : k≤n) (v : M k) :
    (w' j s<w' k t ↔ w j s<w k t) ∧ (w' k t<w' j s ↔ w k t<w j s) := by
  by_cases m : M j
  · exact ⟨e.keep d.right a (iff_of_true m v),e.keep a d.right (iff_of_true v m)⟩
  have g := (e.cut (s:=s) (t:=t) d.right a m v).trans (f.side d u m a v s t)
  have n1 := h.ne (s:=s) (t:=t) d.right a (.inl (fun z => m (z.symm ▸ v)))
  have n2 := e.ne (s:=s) (t:=t) d.right a (.inl (fun z => m (z.symm ▸ v)))
  exact ⟨g,by omega⟩

theorem Safe.same (f : Safe n w M K) (h : Legal n w) (e : Place n w M K w') : Same n w w' := by
  refine ⟨fun a => e.keep a a .rfl,?_⟩
  intro i l s
  have g := forward l
  by_cases a : M i
  · exact (f.compare h e g a g.left a).2
  by_cases b : M (i+1)
  · exact (f.compare h e g.rev b g.right b).1
  exact e.keep g.left g.right (iff_of_false a b)

theorem Safe.live (f : Safe n w M K) (h : Legal n w) (e : Place n w M K w')
    (d : Edge n p i j) (g : Edge n p k l) (u : M i) (v : M k)
    (ne : edge i j ≠ edge k l ∨ s≠t) :
    free (w' i s) (w' j s) (w' k t) (w' l t) := by
  have c : (w' j s<w' l t ↔ w j s<w l t) ∧ (w' l t<w' j s ↔ w l t<w j s) := by
    by_cases a : M l
    · exact f.compare h e d u g.right a
    by_cases b : M j
    · exact And.symm (f.compare h e g v d.right b)
    exact ⟨e.keep d.right g.right (iff_of_false b a),e.keep g.right d.right (iff_of_false a b)⟩
  have b := f.compare (s:=s) (t:=t) h e d u g.left v
  have a := f.compare (s:=t) (t:=s) h e g v d.left u
  unfold free mid
  rw [e.keep d.left g.left (iff_of_true u v),e.keep g.left d.left (iff_of_true v u),
    a.1,a.2,b.1,b.2,c.1,c.2]
  exact h.parallel d g ne

theorem Safe.fixed (f : Safe n w M K) (h : Legal n w) (e : Place n w M K w')
    (d : Edge n p i j) (g : Edge n p k l) (a : ¬ M i) (b : ¬ M j)
    (ne : edge i j ≠ edge k l ∨ s≠t) :
    free (w' i s) (w' j s) (w' k t) (w' l t) := by
  unfold free
  by_cases u : M k <;> by_cases v : M l
  · rw [e.inside d.left d.right g.left a b u,e.inside d.left d.right g.right a b v]
  · rw [e.inside d.left d.right g.left a b u,
      e.mid d.left d.right g.right (iff_of_false a v) (iff_of_false b v)]
    exact f.chamber g u v d a b s t
  · rw [e.inside d.left d.right g.right a b v,
      e.mid d.left d.right g.left (iff_of_false a u) (iff_of_false b u)]
    exact (f.chamber g.rev v u d a b s t).symm
  rw [e.mid d.left d.right g.right (iff_of_false a v) (iff_of_false b v),
      e.mid d.left d.right g.left (iff_of_false a u) (iff_of_false b u)]
  exact h.parallel d g ne

theorem Safe.go (f : Safe n w M K) (h : Legal n w) (e : Place n w M K w')
    (d : Edge n p i j) (g : Edge n p k l) (a : M i)
    (ne : edge i j ≠ edge k l ∨ s≠t) :
    free (w' i s) (w' j s) (w' k t) (w' l t) := by
  by_cases u : M k
  · exact f.live h e d g a u ne
  by_cases v : M l
  · exact (f.live h e d g.rev a v (by rw [show edge l k=edge k l by unfold edge;omega];exact ne)).rev₂
  have z := f.fixed h e g d u v (Or.imp Ne.symm Ne.symm ne)
  have aux {x y : Nat} (x0 : x≤n) (y0 : y≤n)
      (r : x=y → edge i j = edge k l) : w' y t ≠ w' x s :=
    e.ne y0 x0 (Or.imp (fun a b => a (r b.symm)) Ne.symm ne)
  apply z.swap
  · exact aux d.left g.left (fun z => by rw [← z] at g ⊢;rw [d.one g])
  · exact aux d.right g.left (fun z => by
      rw [← z] at g ⊢
      rw [d.rev.one g]
      unfold edge;omega)
  · exact aux d.left g.right (fun z => by
      rw [← z] at g ⊢
      rw [d.one g.rev]
      unfold edge;omega)
  exact aux d.right g.right (fun z => by rw [← z] at g ⊢;rw [d.rev.one g.rev])

theorem Safe.legal (f : Safe n w M K) (h : Legal n w) (e : Place n w M K w') : Legal n w' := by
  refine ⟨fun a b => e.inj a b,fun a b => e.seam h a b,?_⟩
  intro i j s t a b u v
  have d := forward a
  have g := forward b
  rw [u] at d
  have r : edge i (i+1) ≠ edge j (j+1) ∨ s≠t := by
    unfold edge;rw [Nat.min_eq_left (Nat.le_succ i),Nat.min_eq_left (Nat.le_succ j)]
    exact v
  by_cases x : M i
  · exact f.go h e d g x r
  by_cases y : M (i+1)
  · exact (f.go h e d.rev g y (by rw [show edge (i+1) i=edge i (i+1) by unfold edge;omega];exact r)).rev₁
  exact f.fixed h e d g x y r

#print axioms Safe.legal

end

end Ribbon
