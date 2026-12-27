import MorphicLimit

/-!
Avoidability as a function of the alphabet size. An occurrence survives
any letter map, since contiguous positions and positive lengths are
unchanged. A retraction onto the original two letters therefore permits
the same construction over every larger alphabet.
-/

namespace FormulaAvoidability

theorem Factor.map_letters {w : InfiniteWord α} {s : List α}
    (h : Factor w s) (f : α → β) :
    Factor (fun i => f (w i)) (s.map f) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun i => ?_⟩
  have hi : i.val < s.length := by simpa using i.isLt
  have e := congrArg f (hp ⟨i.val,hi⟩)
  simpa only [List.get_eq_getElem, List.getElem_map] using e

theorem Occurs.map_letters {w : InfiniteWord α} (h : Occurs w) (f : α → β) :
    Occurs (fun i => f (w i)) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,u,v⟩ := h
  refine ⟨a.map f,b.map f,c.map f,d.map f,?_,?_,?_,?_,?_,?_⟩
  · simpa using ha
  · simpa using hb
  · simpa using hc
  · simpa using hd
  · simpa only [List.map_append] using u.map_letters f
  · simpa only [List.map_append] using v.map_letters f

theorem unary_unavoidable (w : InfiniteWord (Fin 1)) : Occurs w := by
  apply occurs_of_eventuallyPeriodic
  refine ⟨0,1,by decide,?_⟩
  intro i
  apply Fin.ext
  have a := (w (0+i+1)).isLt
  have b := (w (0+i)).isLt
  omega

theorem index_two_of_binary (binary : BinaryAvoidable) (k : Nat) :
    (∃ w : InfiniteWord (Fin k), Avoids w) ↔ 2 ≤ k := by
  constructor
  · rintro ⟨w,h⟩
    by_cases e : k = 1
    · subst k
      exact (h (unary_unavoidable w)).elim
    have pos := (w 0).isLt
    omega
  · intro big
    obtain ⟨w,h⟩ := binary
    let e : Fin 2 → Fin k := fun x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt big⟩
    let p : Fin k → Fin 2 := fun x => ⟨x.val%2,Nat.mod_lt _ (by decide)⟩
    have eq : (fun i => p (e (w i))) = w :=
      funext fun i => Fin.ext (Nat.mod_eq_of_lt (w i).isLt)
    refine ⟨fun i => e (w i), ?_⟩
    intro bad
    have lift := bad.map_letters p
    rw [eq] at lift
    exact h lift

#print axioms unary_unavoidable
#print axioms index_two_of_binary

end FormulaAvoidability
