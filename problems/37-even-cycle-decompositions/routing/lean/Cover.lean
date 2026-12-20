import Std

/- The parity equations in the cycle double cover argument. A row at a
vertex lists the two cover indices at each incident edge. We allow both
orderings, independently at each end. -/
namespace Routing.Cover

variable {J E V : Type}

def different (f : J → Bool) (a : J × J) : Bool := f a.1 ^^ f a.2

def orient (b : Bool) (i j : J) : J × J :=
  if b then (i,j) else (j,i)

inductive Turns (J : Type) : List (J × J) → Prop
| two (i j : J) (a b : Bool) :
    Turns J [orient a i j, orient b i j]
| three (i j k : J) (a b c : Bool) :
    Turns J [orient a i j, orient b j k, orient c k i]

def parity : List Bool → Bool
| [] => false
| b :: L => b ^^ parity L

theorem orientDiff (f : J → Bool) (b : Bool) (i j : J) :
    different f (orient b i j) = (f i ^^ f j) := by
  cases b <;> simp [orient,different,Bool.xor_comm]

theorem turnsEven (f : J → Bool) {R : List (J × J)} (ok : Turns J R) :
    parity (R.map (different f)) = false := by
  cases ok with
  | two i j a b =>
    simp only [List.map,parity,orientDiff]
    exact (show ∀ p : Bool, (p ^^ (p ^^ false)) = false by decide) _
  | three i j k a b c =>
    simp only [List.map,parity,orientDiff]
    exact (show ∀ p q r : Bool,
      ((p ^^ q) ^^ ((q ^^ r) ^^ ((r ^^ p) ^^ false))) = false by decide) _ _ _

/-- A switch can toggle the two indicated indices. The last two fields
say every nonempty even edge set meets a switch, index values propagate
across the underlying connected graph, and every index occurs. -/
structure Data (J E V : Type) where
  ends : E → J × J
  star : V → List E
  turns : ∀ v, Turns J ((star v).map ends)
  can : J → J → Prop
  hit : ∀ x : E → Bool, (∀ v, parity ((star v).map x) = false) →
    (∃ e, x e = true) → ∃ e, x e = true ∧ can (ends e).1 (ends e).2
  propagate : ∀ f : J → Bool, (∀ e, f (ends e).1 = f (ends e).2) →
    ∀ i j, f i = f j

theorem connected (G : Data J E V) (f : J → Bool)
    (same : ∀ a b, G.can a b → f a = f b) (i j : J) : f i = f j := by
  let x := fun e => different f (G.ends e)
  have even : ∀ v, parity ((G.star v).map x) = false := by
    intro v
    simpa only [List.map_map,Function.comp_def,x] using turnsEven f (G.turns v)
  have none : ¬ ∃ e, x e = true := by
    intro some
    obtain ⟨e,h,t⟩ := G.hit x even some
    simp [x,different,same _ _ t] at h
  apply G.propagate f _ i j
  intro e
  have h : x e ≠ true := fun eq => none ⟨e,eq⟩
  exact (show ∀ p q : Bool, (p ^^ q) ≠ true → p=q by decide) _ _ h

variable [DecidableEq J]

def unit (i : J) (j : J) := decide (i = j)

def fire (L : List (J × J)) (i : J) : Bool :=
  parity (L.map (fun p => unit p.1 i ^^ unit p.2 i))

def legal (G : Data J E V) (L : List (J × J)) :=
  ∀ p ∈ L, G.can p.1 p.2

theorem catParity (A B : List Bool) :
    parity (A++B) = (parity A ^^ parity B) := by
  induction A with
  | nil => simp [parity]
  | cons a A ih =>
    rw [List.cons_append,parity,parity,ih]
    exact (show ∀ p q r : Bool, (p ^^ (q ^^ r)) = ((p ^^ q) ^^ r) by decide) _ _ _

theorem catFire (A B : List (J × J)) (i : J) :
    fire (A++B) i = (fire A i ^^ fire B i) := by
  simp only [fire,List.map_append,catParity]

omit [DecidableEq J] in
theorem catLegal {G : Data J E V} (A B : List (J × J)) (a : legal G A)
    (b : legal G B) : legal G (A++B) := by
  intro p h
  rcases List.mem_append.mp h with left|right
  · exact a p left
  · exact b p right

def transport (G : Data J E V) (a b : J) :=
  ∃ L, legal G L ∧ ∀ i, fire L i = (unit a i ^^ unit b i)

theorem chain {G : Data J E V} {a b c : J} (u : transport G a b) (v : transport G b c) :
    transport G a c := by
  obtain ⟨A,hA,eA⟩ := u
  obtain ⟨B,hB,eB⟩ := v
  refine ⟨A++B,catLegal A B hA hB,fun i => ?_⟩
  rw [catFire,eA,eB]
  exact (show ∀ p q r : Bool, ((p ^^ q) ^^ (q ^^ r)) = (p ^^ r) by decide) _ _ _

theorem carry (G : Data J E V) (a b : J) : transport G a b := by
  classical
  let f := fun i => decide (transport G a i)
  have same : ∀ i j, G.can i j → f i = f j := by
    intro i j e
    have h : legal G [(i,j)] := by simp [legal,e]
    have t : transport G i j := ⟨[(i,j)],h,by simp [fire,parity]⟩
    have r : transport G j i := ⟨[(i,j)],h,by simp [fire,parity,Bool.xor_comm]⟩
    have iff : transport G a i ↔ transport G a j :=
      ⟨fun w => chain w t, fun w => chain w r⟩
    simp only [f,iff]
  have ha : transport G a a := ⟨[],by simp [legal],by simp [fire,parity]⟩
  have h := connected G f same a b
  simpa [f,ha] using h

def defect (R : List J) (i : J) := parity (R.map (fun j => unit j i))

/-- Repeated occurrences encode addition mod two. -/
theorem clearEven (G : Data J E V) (R : List J) (even : R.length % 2 = 0) :
    ∃ L, legal G L ∧ ∀ i, (defect R i ^^ fire L i) = false := by
  match R with
  | [] => exact ⟨[],by simp [legal],by simp [fire,parity,defect]⟩
  | [_] => simp at even
  | a::b::S =>
    obtain ⟨A,h,e⟩ := carry G a b
    obtain ⟨B,u,t⟩ := clearEven G S (by simp only [List.length_cons] at even; omega)
    refine ⟨A++B,catLegal A B h u,fun i => ?_⟩
    rw [catFire,e]
    change ((unit a i ^^ (unit b i ^^ defect S i)) ^^
           ((unit a i ^^ unit b i) ^^ fire B i)) = false
    exact (show ∀ x y p q : Bool, (p ^^ q) = false →
      ((x ^^ (y ^^ p)) ^^ ((x ^^ y) ^^ q)) = false by decide) _ _ _ _ (t i)
termination_by R.length

end Routing.Cover
