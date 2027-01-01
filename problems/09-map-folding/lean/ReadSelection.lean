import DivisionBlocks

/-! The two matching descriptions agree on an uninterrupted interval.
The intervening charge in Selection is always measured in the original
word. The inverse translation therefore requires all intermediate steps. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {v w : List Nat} {x y : Nat} {l m : List Pulse}

theorem pulseList.pegs (r : Road) (o : x≤y) :
    (r.pulseList x y).map r.peg = marks (r.level x) (r.letters x (y-x)) := by
  generalize h : y-x=n
  induction n generalizing x with
  | zero =>
    have t : x=y := by omega
    subst x
    simp [pulseList,letters,marks]
  | succ n ih =>
    have t : x<y := by omega
    have b := ih t (show y-(x+1)=n by omega)
    rw [level_step] at b
    rw [pulseList.head r t,letters,marks]
    by_cases a : r.straight x
    · have s := (is_pulse r x).mpr a
      rw [mark_zero s,Int.add_zero] at b
      rw [if_pos a,if_pos s,List.map_cons,b]
      rfl
    rw [if_neg a,if_neg (mt (is_pulse r x).mp a),b]

private theorem peg_parts (e : v.map r.peg=l++m) :
    ∃ a b, v=a++b ∧ a.map r.peg=l ∧ b.map r.peg=m := by
  induction l generalizing v with
  | nil => exact ⟨[],v,rfl,rfl,e⟩
  | cons x l ih =>
    cases v with
    | nil => contradiction
    | cons i v =>
      obtain ⟨rfl,t⟩ := List.cons.inj e
      obtain ⟨a,b,rfl,f,g⟩ := ih t
      exact ⟨i::a,b,rfl,by rw [List.map_cons,f],g⟩

private theorem peg_one {z : Pulse} (e : v.map r.peg=[z]) :
    ∃ i, v=[i] ∧ r.peg i=z := by
  cases v with
  | nil => contradiction
  | cons i v =>
    obtain ⟨a,b⟩ := List.cons.inj e
    exact ⟨i,by rw [List.map_eq_nil_iff.mp b],a⟩

theorem select_pegs (s : Supports l) (e : v.map r.peg=l)
    (b : x≤y) (h : r.pulseList x y=v) : r.Selection v := by
  induction s generalizing v x y with
  | nil =>
    rw [List.map_eq_nil_iff.mp e]
    exact .nil
  | free t _ =>
    obtain ⟨i,rfl,rfl⟩ := peg_one e
    exact .still ((r.grade_pos i).symm.trans t)
  | app _ _ ih jh =>
    obtain ⟨v,w,rfl,f,g⟩ := peg_parts e
    obtain ⟨k,u,v1,a,c⟩ := pulseList.decompose h b
    exact .join (ih f u a) (jh g v1 c)
  | @bind a b1 t _ p q z _ ih =>
    cases v with
    | nil => contradiction
    | cons i v =>
      obtain ⟨rfl,f⟩ := List.cons.inj e
      obtain ⟨w,k,rfl,u,m⟩ := peg_parts f
      obtain ⟨j,rfl,rfl⟩ := peg_one m
      obtain ⟨_,o,_,_,g⟩ := pulseList.front h b
      obtain ⟨k,d,t1,l,n⟩ := pulseList.decompose g o
      obtain ⟨d1,_,_,f1,_⟩ := pulseList.front n t1
      have r1 : i<j := by omega
      have w1 : r.pulseList (i+1) j = w := by
        rw [pulseList.append r d d1,l,f1,List.append_nil]
      have t2 := pulseList.pegs r r1
      rw [w1,u] at t2
      have a1 : r.OrderedEnds i j := by
        rw [OrderedEnds,Nat.min_eq_left (by omega : i≤j),Nat.max_eq_right (by omega : i≤j)]
        exact .inr ⟨p,q,t2 ▸ z⟩
      exact Selection.enclose a1 (ih u d l)

theorem segment_selection (o : x≤y) :
    r.SegmentSupport x y ↔ r.Selection (r.pulseList x y) :=
  ⟨fun s => select_pegs s (pulseList.pegs r o) o rfl,fun s => s.segment o rfl⟩

#print axioms segment_selection

end Morgan.Bank.Road
