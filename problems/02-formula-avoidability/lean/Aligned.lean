import MarkedCuts

/-!
A nonempty marked fragment that begins and ends at true boundaries
is the complete encoding of what is read at its marked starts.
-/

namespace FormulaAvoidability.B5.Marked

variable {m : Letter → List β}

private theorem strict_tail_false {p q : Tape β} {a : Atom β} {x : Letter}
    {u : List β} (h : p ++ a :: q = annotate x false u) : a.first = false := by
  induction u generalizing p with
  | nil => simp [annotate] at h
  | cons c u ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, annotate, List.cons.injEq] at h
      exact congrArg Atom.first h.1
    | cons b p =>
      simp only [List.cons_append, annotate, List.cons.injEq] at h
      exact ih h.2

private theorem start_boundary {p q : Tape β} {a : Atom β} {v : List Letter}
    (h : p ++ a :: q = encode m v) (first : a.first = true) :
    ∃ w, a :: q = encode m w := by
  induction v generalizing p with
  | nil => simp [encode] at h
  | cons x v ih =>
    cases p with
    | nil => exact ⟨x :: v,h⟩
    | cons b p =>
      change (b :: p) ++ a :: q = block m x ++ encode m v at h
      rcases List.append_eq_append_iff.mp h with ⟨r,e,f⟩|⟨r,_,f⟩
      · cases r with
        | nil => exact ⟨v,by simpa using f⟩
        | cons c r =>
          simp only [List.cons_append, List.cons.injEq] at f
          have g : c.first = true := by rw [← f.1, first]
          unfold block at e
          cases hx : m x with
          | nil => simp [hx, annotate] at e
          | cons d t =>
            simp only [hx,annotate,List.cons_append,List.cons.injEq] at e
            have bad := strict_tail_false e.2.symm
            simp [g] at bad
      · exact ih f.symm

private theorem last_boundary {p q : Tape β} {a : Atom β} {x : Letter}
    {u : List β} {flag : Bool} (h : p ++ a :: q = annotate x flag u)
    (last : a.last = true) : q = [] := by
  induction u generalizing p flag with
  | nil => simp [annotate] at h
  | cons c u ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, annotate, List.cons.injEq] at h
      rw [h.1] at last
      have empty : u = [] := by simpa using last
      rw [h.2, empty, annotate]
    | cons b p =>
      simp only [List.cons_append, annotate, List.cons.injEq] at h
      exact ih h.2

private theorem complete_prefix {p q : Tape β} {a : Atom β} {v : List Letter}
    (h : p ++ a :: q = encode m v) (last : a.last = true) :
    ∃ w, p ++ [a] = encode m w := by
  induction v generalizing p with
  | nil => simp [encode] at h
  | cons x v ih =>
    change p ++ a :: q = block m x ++ encode m v at h
    rcases List.append_eq_append_iff.mp h with ⟨r,e,f⟩|⟨r,e,f⟩
    · cases r with
      | nil =>
        rw [List.append_nil] at e
        obtain ⟨w,hw⟩ := ih (p := []) (by simpa using f)
        exact ⟨x :: w,by rw [← e]; change _ = block m x ++ encode m w; rw [← hw]; rfl⟩
      | cons b r =>
        simp only [List.cons_append, List.cons.injEq] at f
        rw [← f.1] at e
        have empty := last_boundary (x := x) (flag := true) (u := m x) e.symm last
        rw [empty] at e
        exact ⟨[x],by rw [← e]; simp [encode]⟩
    · obtain ⟨w,hw⟩ := ih f.symm
      refine ⟨x :: w,?_⟩
      change _ = block m x ++ encode m w
      rw [e, List.append_assoc, hw]

theorem Present.complete {s : Tape β} (hn : ∀ x, m x ≠ []) (hs : Present m s)
    (beginning : Begins s 0) (ending : Ends s 0) : s = encode m (read s) := by
  obtain ⟨n, p, q, hp⟩ := hs
  have h : ∃ v, s ++ q = encode m v := by
    rw [List.append_assoc] at hp
    cases s with
    | nil => simp [Begins] at beginning
    | cons a s => exact start_boundary hp (by simpa [Begins] using beginning)
  obtain ⟨v, hv⟩ := h
  have he : ∃ w, s = encode m w := by
    have nz : s ≠ [] := by intro eq; simp [eq, Begins] at beginning
    obtain ⟨a,t,ht⟩ := List.exists_cons_of_ne_nil (show s.reverse ≠ [] by simpa using nz)
    have eq : s = t.reverse ++ [a] := by simpa using congrArg List.reverse ht
    rw [eq] at ending hv ⊢
    have last : a.last = true := by
      simpa [Ends, List.getElem?_append_right] using ending
    rw [List.append_assoc, List.singleton_append] at hv
    exact complete_prefix hv last
  obtain ⟨w, rfl⟩ := he
  rw [read_encode hn]

theorem Present.wholeBlocks {s : Tape β} (hn : ∀ x, m x ≠ []) (hs : Present m s)
    (beginning : Begins s 0) (ending : Ends s 0) :
    ∃ i j, block m i <+: s ∧ block m j <:+ s ∧
      [i] <+: read s ∧ [j] <:+ read s := by
  have eq := hs.complete hn beginning ending
  have live := beginning.nonempty
  obtain ⟨i, a, head⟩ := List.exists_cons_of_ne_nil live
  obtain ⟨j, b, tail⟩ := List.exists_cons_of_ne_nil (show (read s).reverse ≠ [] by simpa using live)
  have last : read s = b.reverse ++ [j] := by simpa using congrArg List.reverse tail
  refine ⟨i, j, ?_, ?_, ⟨a,head.symm⟩, ⟨b.reverse,last.symm⟩⟩
  · rw [eq, head]
    exact List.prefix_append (block m i) (encode m a)
  · rw [eq, last, encode_append, show encode m [j] = block m j by simp [encode]]
    exact List.suffix_append _ _

#print axioms Present.complete
#print axioms Present.wholeBlocks

end FormulaAvoidability.B5.Marked
