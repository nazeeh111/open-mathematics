import TraceCuts

/-! Two free gaps define a free cut relative to one another.
We use a leaf to rule out the only ambiguous cancellation. -/
namespace Morgan.Trace

open Morgan.Bank Morgan.Bank.Road

variable {r : Road} {i j k n x y p : Nat} {v w u l t : List Nat}


theorem avoids (d : r.Tour x l) (c : r.Core) (a : r.TipIn l p) (b : v.Nodup)
    (f : ∀ k∈v, k∈l) (h : Closed (v.map (bottom r l))) : p∉v := by
  intro m
  have t := h.balanced p
  rw [unit_sum _ _ b a.1,if_pos m] at t
  have g : (v.map (fun i => r.increment i p)).sum = 0 := by
    clear b m t h
    induction v with
    | nil => rfl
    | cons i v ih =>
      rw [List.map_cons,List.sum_cons,a.still d c _ (f i (by simp)),
        ih (fun k b => f k (by simp [b])),Int.add_zero]
  omega

theorem Free.between (a : Free r u (v++w)) (b : Free r (u++v) w)
    (d : r.Tour x (u++v++w)) (c : r.Core) : Free r v (w++u) := by
  have f (k) (m : k∈v++(w++u)) : k∈u++v++w := by
    simp only [List.mem_append] at m ⊢
    rcases m with h|h|h <;> simp [h]
  unfold Free at a b
  rw [← List.append_assoc] at a
  rcases a with h|h <;> rcases b with g|g
  · exact .inl ((g.step_prefix h).step_keep f)
  · exact .inr ((g.step_join h).step_keep f)
  · by_cases e : v=[]
    · subst v
      exact .inl .nil
    obtain ⟨i,t⟩ := List.exists_mem_of_ne_nil v e
    obtain ⟨p,z⟩ := d.find_tip c (by simp [t] : i∈u++v++w)
    have m := avoids d c z (List.pairwise_append.mp (distinct d)).1
      (fun k a => List.mem_append.mpr (.inl a)) g
    have l : (v++w).Nodup := by
      have o := distinct d
      rw [List.append_assoc] at o
      exact (List.pairwise_append.mp o).2.1
    have n := avoids d c z l
      (by intro k a; rw [List.append_assoc]; exact List.mem_append.mpr (.inr a)) h
    have q := z.1
    simp only [List.mem_append] at q m n
    rcases q with (h|h)|h
    · exact (m (.inl h)).elim
    · exact (m (.inr h)).elim
    exact (n (.inr h)).elim
  exact .inl ((h.step_suffix g).step_keep f)

theorem Free.restrict (d : r.Tour x (u++(v++w)++t))
    (a : r.Retrace (retained (u++(v++w)++t)) u)
    (b : r.Retrace (retained (u++(v++w)++t)) t)
    (h : Free r (u++v) (w++t)) : Free r v w := by
  have n := List.pairwise_append.mp (distinct d)
  have f (k) (m : k∈v++w) : k∈u++(v++w)++t :=
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inr m)))
  have e := closed_omission a f
    (fun k m p => (List.pairwise_append.mp n.1).2.2 k m k p rfl)
  have q := closed_omission b f
    (fun k m p => n.2.2 k (List.mem_append.mpr (.inr p)) k m rfl)
  unfold Free at h
  rw [← List.append_assoc (u++v), List.append_assoc u v w] at h
  exact h.imp (fun g => (g.step_keep f).step_prefix e) (fun g => (g.step_keep f).step_suffix q)

#print axioms Free.restrict
#print axioms Free.between

end Morgan.Trace
