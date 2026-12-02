import FilterLanguage

namespace FilterLanguage
open QuarticBlock Golay

/-- Ordinary coefficient words, in increasing degree, with integer signs. -/
def rowPairs (n : Nat) (x y : Row) : List (Int × Int) :=
  (List.range n).map fun i => (x i,y i)

def rowLetters (n : Nat) (x y : Row) := (rowPairs n x y).map letter

def linear (c : Code) (k : Nat) (a : Int × Int) :=
  (c.filter[4-k]?.getD 0 : Int)*a.1 - (c.root : Int)*(c.filter[k]?.getD 0 : Int)*a.2

private def prior (p : List (Int × Int)) (i : Nat) := p[i]?.getD (0,0)

/-- Explicit ordinary polynomial congruence for the original integer rows,
including all four trailing coefficient conditions. At degree |past|, the
last four columns, newest first, multiply taps 1,2,3,4. -/
def rowEquation (n : Nat) (c : Code) (x y : Row) : Prop :=
  ∀ (past : List (Int × Int)) d rest,
    rowPairs n x y ++ List.replicate 4 (0,0) = past.reverse ++ d::rest →
    (linear c 0 d + linear c 1 (prior past 0) + linear c 2 (prior past 1) +
     linear c 3 (prior past 2) + linear c 4 (prior past 3))%5 = 0

private theorem roundTrip (x y : Int) (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) :
    signs (digit (letter (x,y)))=(x,y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

private theorem actual_signs (n : Nat) (x y : Row) (hx : binary n x) (hy : binary n y) :
    ((rowLetters n x y).map digit).map signs = rowPairs n x y := by
  unfold rowLetters rowPairs
  simp only [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact roundTrip _ _ (hx i (List.mem_range.mp hi)) (hy i (List.mem_range.mp hi))

private theorem prior_map (past : List Nat) (i : Nat) :
    prior (past.map signs) i=signs (back past i) := by
  simp only [prior,back,List.getElem?_map]
  cases past[i]? <;> rfl

theorem modular_from_rows (n : Nat) (c : Code) (x y : Row) (hx : binary n x) (hy : binary n y)
    (eq : rowEquation n c x y) : modular c (rowLetters n x y) := by
  intro past d rest cut
  have h := congrArg (List.map signs) cut
  simp only [List.map_append,List.map_cons,List.map_reverse,actual_signs n x y hx hy] at h
  rw [show pads.map signs = List.replicate 4 (0,0) by rfl] at h
  have evaluated := eq (past.map signs) (signs d) (rest.map signs) h
  simp only [prior_map] at evaluated
  exact evaluated

private theorem blockLength (c : Code) (a : Letter) : (block c a).length=10 := by
  simp [block]

private theorem expandedLength (c : Code) (outer : List Letter) :
    (outer.flatMap (block c)).length=outer.length*10 := by
  induction outer with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons,List.length_append,blockLength,ih,List.length_cons,Nat.succ_mul]
    omega

private theorem expandedAt (c : Code) (outer : List Letter) (i r : Nat)
    (hi : i<outer.length) (hr : r<10) :
    (outer.flatMap (block c))[i*10+r]? = (block c outer[i])[r]? := by
  induction outer generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      exact List.getElem?_append_left (by simpa only [blockLength] using hr)
    | succ i =>
      have h : (block c a).length ≤ (i+1)*10+r := by rw [blockLength,Nat.succ_mul];omega
      rw [List.getElem?_append_right h,blockLength,show (i+1)*10+r-10=i*10+r by omega]
      exact ih i (by simpa using hi)

private theorem binary_letters : ∀ a : Letter,
    ((signs (digit a)).1 = 1 ∨ (signs (digit a)).1 = -1) ∧
    ((signs (digit a)).2 = 1 ∨ (signs (digit a)).2 = -1) := by decide

private theorem blockAt (c : Code) (a : Letter) (r : Nat) (hr : r<10) :
    (block c a)[r]? = some (letter (combine (signs (digit a)).1 (signs (digit a)).2
      (c.u r) (c.v r))) := by
  simp [block,List.getElem?_eq_getElem (show r<(List.range 10).length by simpa using hr),List.getElem_range]

private theorem rowsAt (n : Nat) (x y : Row) (j : Nat) (hj : j<n) :
    (rowLetters n x y)[j]?=some (letter (x j,y j)) := by
  simp [rowLetters,rowPairs,List.getElem?_eq_getElem (show j<(List.range n).length by simpa using hj),
    List.getElem_range]

private theorem block_sign (c : Code) (a : Letter) (r : Nat) (hr : r<10) :
    let (e,f) := signs (digit a)
    let col := combine e f (c.u r) (c.v r)
    signs (digit (letter col))=col := by
  let e := (signs (digit a)).1
  let f := (signs (digit a)).2
  have pair := binary_letters a
  have h := binary_expansion 1 c (fun _ => e) (fun _ => f)
       (fun _ _ => pair.1) (fun _ _ => pair.2)
  have h1 := h.1 r hr
  have h2 := h.2 r hr
  simp only [expand,Nat.mod_eq_of_lt hr] at h1 h2
  exact roundTrip _ _ h1 h2

/-- Direct bridge from the signed-row quartic congruence to actual
positional block membership at an exactly divisible length. -/
theorem rows_form_blocks (n : Nat) (c : Code) (hc : c ∈ codes) (x y : Row)
    (hx : binary n x) (hy : binary n y) (eq : rowEquation n c x y) :
    ∃ m, n=m*10 ∧ blockWord m c x y := by
  obtain ⟨outer,h⟩ := modular_implies_blocks c hc _ (modular_from_rows n c x y hx hy eq)
  have len := congrArg List.length h
  simp only [rowLetters,rowPairs,List.length_map,List.length_range,expandedLength] at len
  refine ⟨outer.length,len,?_⟩
  intro i hi
  let a := outer[i]
  refine ⟨signs (digit a),(binary_letters a).1,(binary_letters a).2,?_⟩
  intro r hr
  have inRange : i*10+r<n := by omega
  have matchAt := congrArg (fun l : List Letter => l[i*10+r]?) h
  change (rowLetters n x y)[i*10+r]?=(outer.flatMap (block c))[i*10+r]? at matchAt
  rw [expandedAt c outer i r hi hr,blockAt c _ r hr,rowsAt n x y _ inRange] at matchAt
  have v := congrArg (fun z => signs (digit z)) (Option.some.inj matchAt)
  dsimp only at v
  rw [roundTrip _ _ (hx _ inRange) (hy _ inRange)] at v
  exact v.trans (block_sign c a r hr)

/-- No later prime/filter classification or unproved descent assumption is
needed once one of the sixteen codes and its ordinary modular equation are given. -/
theorem quartic_modular_descent (n : Nat) (c : Code) (hc : c ∈ codes) (x y : Row)
    (hx : binary n x) (hy : binary n y) (comp : complementary n x y)
    (eq : rowEquation n c x y) :
    ∃ m, n=m*10 ∧ ∃ e f, binary m e ∧ binary m f ∧ complementary m e f := by
  obtain ⟨m,rfl,blocks⟩ := rows_form_blocks n c hc x y hx hy eq
  exact ⟨m,rfl,(block_word_exists_iff m c hc).mp ⟨x,y,hx,hy,comp,blocks⟩⟩

#print axioms rows_form_blocks
#print axioms quartic_modular_descent

end FilterLanguage
