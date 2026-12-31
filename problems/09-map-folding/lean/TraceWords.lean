import TraceMask

/-! Translate cancellations of vectors back to cancellations of steps.
A split is still tested on the coordinates of the entire parent. -/
namespace Morgan.Trace

open Morgan.Bank Morgan.Bank.Road

variable {r : Road} {i j k n x y p : Nat} {v w u l t : List Nat}


theorem parts {α β} {f : α → β} {s : List α} {a b : List β}
    (e : s.map f=a++b) :
    ∃ m n, s=m++n ∧ m.map f=a ∧ n.map f=b := by
  induction a generalizing s with
  | nil => exact ⟨[],s,rfl,rfl,e⟩
  | cons x a ih =>
    cases s with
    | nil => contradiction
    | cons i s =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      obtain ⟨m,n,rfl,d,g⟩ := ih h
      exact ⟨i::m,n,rfl,by rw [List.map_cons,d],g⟩

theorem one {α β} {f : α → β} {s : List α} {a : β}
    (e : s.map f=[a]) : ∃ i, s=[i] ∧ f i=a := by
  cases s with
  | nil => contradiction
  | cons i s =>
    obtain ⟨h,t⟩ := List.cons.inj e
    exact ⟨i,by rw [List.map_eq_nil_iff.mp t],h⟩

theorem of_top (d : Closed (l.map (top r v))) : r.Retrace (retained v) l := by
  generalize e : l.map (top r v)=b at d
  induction d generalizing l with
  | nil =>
    rw [List.map_eq_nil_iff.mp e]
    exact .nil
  | still =>
    obtain ⟨i,rfl,a⟩ := one e
    refine .still (fun k h => ?_)
    simpa [top,keep,zero,show k∈v from h] using congrFun a k
  | @pair q a _ ih =>
    cases l with
    | nil => contradiction
    | cons i l =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      obtain ⟨m,n,rfl,g,t⟩ := parts h
      obtain ⟨j,rfl,b⟩ := one t
      refine .enclose (Inverse.symm (fun k f => ?_)) (ih g)
      simpa [top,keep,back,show k∈v from f] using congrFun b k
  | append _ _ ih jh =>
    obtain ⟨m,n,rfl,g,t⟩ := parts e
    exact .join (ih g) (jh t)

theorem Closed.step_prefix (h : Closed ((v++w).map (bottom r l)))
    (a : Closed (v.map (bottom r l))) : Closed (w.map (bottom r l)) :=
  a.prefix (List.map_append ▸ h)

theorem Closed.step_suffix (h : Closed ((v++w).map (bottom r l)))
    (a : Closed (w.map (bottom r l))) : Closed (v.map (bottom r l)) :=
  a.suffix (List.map_append ▸ h)

theorem Closed.step_join (h : Closed (v.map (bottom r l)))
    (a : Closed (w.map (bottom r l))) : Closed ((v++w).map (bottom r l)) := by
  rw [List.map_append]
  exact h.append a

theorem Closed.step_keep (h : Closed (v.map (bottom r l)))
    (a : ∀ k∈t, k∈l) : Closed (v.map (bottom r t)) := by
  rw [← sub_bottom r a]
  exact h.keep _

theorem Closed.top_keep (h : Closed (v.map (top r l)))
    (a : ∀ k∈t, k∈l) : Closed (v.map (top r t)) :=
  to_top ((of_top h).restrict a)

theorem closed_omission (a : r.Retrace (retained l) v)
    (b : ∀ k∈t, k∈l) (e : ∀ k∈v, k∉t) : Closed (v.map (bottom r t)) := by
  rw [bot_off r e]
  exact (to_top a).top_keep b

#print axioms of_top
#print axioms closed_omission

end Morgan.Trace
