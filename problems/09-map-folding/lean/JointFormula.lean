import MapFolding

/-!
A polynomial-size description of simultaneous orders on the two strips.
Clauses are indexed by ordered pairs and triples. Diagonal entries of the
pair table are set to false. A pair of distinct pages contributes a
tautology, to keep the exact size independent of the labels.
-/
namespace ThreeRows.Joint
open MapFolding

abbrev Relation (n : Nat) := Cell n → Cell n → Prop
abbrev Table (n : Nat) := Cell n → Cell n → Bool

structure Literal (n : Nat) where
  x : Cell n
  y : Cell n
  positive : Bool

abbrev Clause (n : Nat) := List (Literal n)

variable {n : Nat}

def pos (x y : Cell n) : Literal n := ⟨x,y,true⟩
def neg (x y : Cell n) : Literal n := ⟨x,y,false⟩

def holds (r : Relation n) (a : Literal n) :=
  if a.positive then r a.x a.y else ¬ r a.x a.y

def satisfied (r : Relation n) (c : Clause n) :=
  ∃ a ∈ c, holds r a

def choice (a b : Cell n) :=
  if a = b then [neg a b] else [pos a b,pos b a]

def trans (a b c : Cell n) := [neg a b,neg b c,pos a c]
def unit (e : Crease n) := [pos e.lower e.upper]

def apart (e g : Crease n) :=
  if e.side = g.side then
    [neg e.lower g.lower,neg g.lower e.upper,neg e.upper g.upper]
  else [pos e.lower e.upper,neg e.lower e.upper]

private def grid (r k : Nat) :=
  (List.finRange r).flatMap fun i => (List.finRange k).map fun j => (i,j)

private theorem grid_mem (a : Fin r × Fin k) : a ∈ grid r k := by
  exact List.mem_flatMap.mpr ⟨a.1,List.mem_ofFn.mpr ⟨a.1,rfl⟩,
    List.mem_map.mpr ⟨a.2,List.mem_ofFn.mpr ⟨a.2,rfl⟩,rfl⟩⟩

private theorem seg_mem (e : Segment n) : e ∈ segments n := by
  change e ∈ (grid 2 n).map Sum.inl ++ (grid 3 (n-1)).map Sum.inr
  cases e <;> simp [grid_mem]

def clauses (m : Assignment n) : List (Clause n) :=
  let xs := grid 3 n
  let es := (segments n).map m.segment
  (xs.flatMap fun x => xs.map (choice x)) ++
  (xs.flatMap fun x => xs.flatMap fun y => xs.map (trans x y)) ++
  es.map unit ++
  (es.flatMap fun e => es.map (apart e))

theorem count (m : Assignment n) (hn : 0 < n) :
    (clauses m).length =
      (3*n)^2 + (3*n)^3 + (5*n-3) + (5*n-3)^2 := by
  have cells : (grid 3 n).length = 3*n := by
    simp [grid,List.length_flatMap,List.map_const']
    omega
  have segs : (segments n).length = 5*n-3 := by rw [segment_count]; omega
  simp [clauses,List.length_flatMap,List.map_const',Function.comp_def,
    cells,segs,Nat.pow_succ,Nat.mul_assoc,Nat.add_assoc]

theorem short (m : Assignment n) : ∀ c ∈ clauses m, c.length ≤ 3 := by
  simp only [clauses,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map]
  simp [choice,trans,unit,apart,apply_ite List.length]
  constructor <;> intros <;> split <;> decide

private theorem choice_iff (r : Relation n) (a b : Cell n) :
    satisfied r (choice a b) ↔
      (if a = b then ¬r a b else r a b ∨ r b a) := by
  by_cases h : a = b <;> simp [h,choice,satisfied,holds,pos,neg]

private theorem implication (a b c : Prop) :
    (¬a ∨ ¬b ∨ c) ↔ (a → b → c) := by
  by_cases p : a <;> by_cases q : b <;> simp [p,q]

private theorem trans_iff (r : Relation n) (a b c : Cell n) :
    satisfied r (trans a b c) ↔ (r a b → r b c → r a c) := by
  simp [trans,satisfied,holds,pos,neg,implication]

private theorem unit_iff (r : Relation n) (e : Crease n) :
    satisfied r (unit e) ↔ r e.lower e.upper := by
  simp [unit,satisfied,holds,pos]

private theorem apart_iff (r : Relation n) (e g : Crease n) :
    satisfied r (apart e g) ↔
      (e.side = g.side → ¬ (r e.lower g.lower ∧ r g.lower e.upper ∧ r e.upper g.upper)) := by
  by_cases h : e.side = g.side <;> simp [h,apart,satisfied,holds,pos,neg,implication,Classical.em]

theorem correct (m : Assignment n) (r : Relation n) :
    (∀ c ∈ clauses m, satisfied r c) ↔ ValidStack m r := by
  simp only [clauses,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
    grid_mem,seg_mem,true_implies,choice_iff,trans_iff,unit_iff,apart_iff]
  constructor
  · rintro ⟨⟨⟨pairs,step⟩,directions⟩,pages⟩
    refine ⟨fun a => ?_,fun {_ _ _} p q => step _ _ _ p q,?_,directions,?_⟩
    · simpa using pairs a a
    · intro a b h
      simpa only [if_neg h] using pairs a b
    · intro e g h bad
      exact bad.elim (pages e g h) (pages g e h.symm)
  · rintro ⟨irrefl,step,pairs,directions,pages⟩
    refine ⟨⟨⟨?_,fun _ _ _ a b => step a b⟩,directions⟩,?_⟩
    · intro a b
      split
      · subst b
        exact irrefl a
      · exact pairs _ _ ‹_›
    · intro e g h bad
      exact pages e g h (.inl bad)

end ThreeRows.Joint
