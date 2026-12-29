import TourSigns

/-! Noncrossing pairs on a cyclic list. Leaving a negative step unmatched is allowed. Reading the full list in the original order recovers a matching on the path. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {v w : List Nat} {x y : Nat}

inductive Selection (r : Road) : List Nat → Prop
  | nil : Selection r []
  | still {i} : r.dir i=false → Selection r [i]
  | enclose {i j v} : r.OrderedEnds i j → Selection r v → Selection r (i :: v ++ [j])
  | join {v w} : Selection r v → Selection r w → Selection r (v++w)

theorem Selection.first (h : r.Selection (i :: v)) :
    (r.dir i=false ∧ r.Selection v) ∨
    ∃ j x y, v = x ++ j :: y ∧ r.OrderedEnds i j ∧ r.Selection x ∧ r.Selection y := by
  generalize t : i :: v = l at h
  induction h generalizing v with
  | nil => contradiction
  | still f =>
    cases t
    exact .inl ⟨f,.nil⟩
  | @enclose p q x e w _ =>
    cases t
    exact .inr ⟨q,x,[],rfl,e,w,.nil⟩
  | @join x y a b ih jh =>
    cases x with
    | nil => exact jh t
    | cons z x =>
      cases t
      rcases ih rfl with ⟨f,g⟩|⟨j,u,w,e,f,g,h⟩
      · exact .inl ⟨f,.join g b⟩
      exact .inr ⟨j,u,w++y,by simp [e],f,g,.join h b⟩

theorem Selection.rotate_one (h : r.Selection (i :: v)) : r.Selection (v++[i]) := by
  rcases h.first with ⟨u,t⟩|⟨j,x,y,rfl,e,a,b⟩
  · exact .join t (.still u)
  simpa using a.join (b.enclose e.flip)

theorem Selection.rotate (h : r.Selection (v++w)) : r.Selection (w++v) := by
  induction v generalizing w with
  | nil => simpa using h
  | cons i v ih =>
    have e : r.Selection (i :: (v++w)) := h
    have a := e.rotate_one
    rw [List.append_assoc] at a
    simpa using ih a


theorem pulseList.no_pulse (f : r.pulseList x y = []) (o : x≤y) :
    r.SegmentSupport x y := by
  apply SegmentSupport.ground r o
  intro k h t s
  have m : k∈r.pulseList x y := by
    simp [pulseList,List.mem_range',s]
    exact ⟨k-x,by omega,by omega⟩
  rw [f] at m
  cases m

theorem pulseList.front (f : r.pulseList x y = k :: v) (o : x≤y) :
    x≤k ∧ k<y ∧ r.straight k ∧ r.pulseList x k=[] ∧ r.pulseList (k+1) y=v := by
  generalize h : y-x=n
  induction n generalizing x with
  | zero =>
    simp [pulseList,h] at f
  | succ n ih =>
    have d : x<y := by omega
    rw [pulseList.head r d] at f
    split at f
    · next s =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj f
      exact ⟨Nat.le_refl _,d,s,by simp [pulseList],rfl⟩
    next s =>
      obtain ⟨a,b,g,e,t⟩ := ih f d (by omega)
      exact ⟨by omega,b,g,by rw [pulseList.head r (show x<k by omega),if_neg s,e],t⟩

theorem pulseList.decompose (f : r.pulseList x y = v++w) (o : x≤y) :
    ∃ z, x≤z ∧ z≤y ∧ r.pulseList x z=v ∧ r.pulseList z y=w := by
  induction v generalizing x with
  | nil => exact ⟨x,Nat.le_refl _,o,by simp [pulseList],f⟩
  | cons i v ih =>
    obtain ⟨a,b,s,l,u⟩ := pulseList.front (v:=v++w) f o
    obtain ⟨z,h,t,q,g⟩ := ih u b
    refine ⟨z,by omega,t,?_,g⟩
    rw [pulseList.append r a (show i≤z by omega),l,List.nil_append,
      pulseList.head r (show i<z by omega),if_pos s,q]

theorem Selection.segment (d : r.Selection v) (o : x≤y) (f : r.pulseList x y = v) :
    r.SegmentSupport x y := by
  induction d generalizing x y with
  | nil => exact pulseList.no_pulse f o
  | @still i u =>
    obtain ⟨a,b,_,l,w⟩ := pulseList.front f o
    exact ((pulseList.no_pulse l a).join (.loose (fun _ => u)) a (Nat.le_succ _)).join
      (pulseList.no_pulse w b) (by omega) b
  | @enclose i j v e _ ih =>
    obtain ⟨a,b,s,l,w⟩ := pulseList.front (v:=v++[j]) f o
    obtain ⟨z,h,t,q,g⟩ := pulseList.decompose w b
    obtain ⟨h',t',s',l',w'⟩ := pulseList.front g t
    have m : i<j := by omega
    have d := (ih h q).join (pulseList.no_pulse l' h') h h'
    rw [OrderedEnds,Nat.min_eq_left (Nat.le_of_lt m),Nat.max_eq_right (Nat.le_of_lt m)] at e
    exact ((pulseList.no_pulse l a).join (e.apply m s s' d) a (by omega)).join
      (pulseList.no_pulse w' t') (by omega) t'
  | join _ _ ih jh =>
    obtain ⟨z,h,t,q,g⟩ := pulseList.decompose f o
    exact (ih h q).join (jh t g) h t

#print axioms Selection.rotate
#print axioms Selection.segment
end Morgan.Bank.Road
