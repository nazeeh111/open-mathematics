import IncidentPair

/-! A smallest obstructing list of length greater than two has an enclosing step whose arms both miss all the available cuts. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l : List Nat} {x p : Nat}

/-- The nearest enclosing step that still belongs to the list. -/
def Encloser (r : Road) (l : List Nat) (p i : Nat) :=
  p ∈ l ∧ r.transit p i ∧ ∀ j, j ∈ l → r.transit p j → ¬ r.transit j i

theorem free_increment (a : r.Active) (s : r.Branch i)
    (f : ¬r.transit k i) :
    r.increment i k = (if k=i ∧ r.dir i=true then 1 else 0) := by
  by_cases eq : k=i
  · subst k
    have u := a.enter s.within s.pulse
    have v := a.leave s.within s.pulse
    cases b : r.dir i <;> simp [base,b,increment] at u v ⊢ <;> omega
  have d : k<i+1 ↔ k<i := by omega
  simp only [increment,wind,crossing,total_step,signal_off f,Int.add_zero,d,
    Int.sub_self,eq,false_and,if_false]

theorem BlockedList.enclosed (d : r.BlockedList x l) (c : r.Core) (m : 2<l.length)
    (h : r.Incident l i) : ∃ p, p∈l ∧ r.transit p i := by
  apply Classical.byContradiction
  intro n
  have s := d.tour.steps i h.1
  have z (k) (e : k∈l) := free_increment (k:=k) c.active s (fun t => n ⟨k,e,t⟩)
  cases a : r.dir i
  · exact d.audible h (fun k e => by simpa [a] using z k e)
  have u (k) (e : k∈l) : r.lowerAt (i+1) k=r.lowerAt i k := by
    have q := z k e
    simp [a,increment] at q
    unfold lowerAt
    split at q <;> split <;> split <;> omega
  rcases h with ⟨e,f|f⟩
  · apply d.separate m e f
    intro j b k w
    rw [u j b,u k w]
    exact f j b k w
  apply d.separate m e _ f
  intro j b k w
  rw [← u j b,← u k w]
  exact f j b k w

theorem BlockedList.parent (d : r.BlockedList x l) (c : r.Core) (m : 2<l.length)
    (h : r.Incident l i) : ∃ p, r.Encloser l p i := by
  obtain ⟨p,b,t⟩ := d.enclosed c m h
  let F := fun k => ∃ p, p∈l ∧ r.transit p i ∧ r.spanSize p=k
  have e : ∃ k, F k := ⟨_,p,b,t,rfl⟩
  obtain ⟨_,⟨q,a,u,rfl⟩,n⟩ := pick_first F e
  refine ⟨q,a,u,?_⟩
  intro j y f z
  exact n _ (c.good.smaller_span (d.tour.steps j y).within f) ⟨j,y,z,rfl⟩

private theorem max_on_list (P : Nat → Prop) (f : Nat → Nat)
    (h : ∃ i ∈ l, P i) : ∃ i ∈ l, P i ∧ ∀ j ∈ l, P j → f j ≤ f i := by
  classical
  induction l with
  | nil => simp at h
  | cons i l ih =>
    by_cases k : ∃ j ∈ l, P j
    · obtain ⟨j,a,t,q⟩ := ih k
      by_cases z : P i ∧ f j ≤ f i
      · refine ⟨i,by simp,z.1,?_⟩
        intro x m u
        rcases List.mem_cons.mp m with rfl|e
        · exact Nat.le_refl _
        exact Nat.le_trans (q x e u) z.2
      refine ⟨j,by simp [a],t,?_⟩
      intro x m u
      rcases List.mem_cons.mp m with rfl|e
      · exact Nat.le_of_not_gt (fun d => z ⟨u,Nat.le_of_lt d⟩)
      exact q x e u
    obtain ⟨j,b,t⟩ := h
    have eq := (List.mem_cons.mp b).resolve_right (fun g => k ⟨j,g,t⟩)
    subst j
    refine ⟨i,by simp,t,?_⟩
    intro x m u
    rw [(List.mem_cons.mp m).resolve_right (fun g => k ⟨x,g,u⟩)]
    exact Nat.le_refl _

/-- The enclosing step of an outermost incident step has neither
arm at an available cut. -/
theorem BlockedList.escape (d : r.BlockedList x l) (c : r.Core) (m : 2<l.length) :
    ∃ i p, r.Incident l i ∧ r.Encloser l p i ∧ ¬r.Incident l p := by
  have g := d.tour
  have f : ∃ i ∈ l, r.Incident l i := by
    cases l with
    | nil => simp at m
    | cons i v => exact ⟨i,by simp,by simp,.inl g.start_on_first⟩
  obtain ⟨i,e,h,y⟩ := max_on_list (r.Incident l) r.spanSize f
  obtain ⟨p,b⟩ := d.parent c m h
  refine ⟨i,p,h,b,?_⟩
  intro a
  exact Nat.not_le_of_lt (c.good.smaller_span (g.steps i e).within b.2.1) (y p b.1 a)

#print axioms BlockedList.escape
end Morgan.Bank.Road
