import CactusPorts

/-! Finite port systems for one triple-spoke center and two separated centers.
A signature is a natural-number bit mask on the nine CactusPorts.states.
The single-star table has a gluing witness for each entry, and every one of
the 6,561 concrete assignments is checked for omitted outcomes.
The interpretation of the labeled patches as boundary triangles is in
factors/single-star.md. -/

namespace StarContacts
open CactusPorts
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ordinary : List Nat := [94,222,223,237,239,243,247,251,253,254,255]
def seeds : List Nat := [205,207,221,223,239,253,254,255]
def special : List Nat := [203,205,206,207,211,213,214,215,218,219,220,221,222,223,227,229,230,231,233,235,236,237,238,239,241,242,243,245,246,247,248,249,250,251,252,253,254,255]
def seriesTable : Array (Array Nat) := #[
  #[1,0,4,0,0,0,0,0,0],
  #[0,0,0,0,128,0,0,0,0],
  #[0,0,0,1,0,4,0,0,0],
  #[8,0,32,0,0,0,0,0,0],
  #[0,0,0,0,0,0,16,0,16],
  #[0,0,0,8,0,32,0,0,0],
  #[0,2,0,0,0,0,64,128,256],
  #[0,0,0,0,0,0,128,0,128],
  #[0,2,0,0,0,0,256,128,64]]
def ringRows : Array Nat := #[1,16,8,4,2,32,384,320,192]
def starTable : Array (Array Nat) := #[
  #[0,0,0,0,0,0,64,128,256],
  #[0,0,0,128,0,4,0,0,0],
  #[0,0,0,64,128,2,0,0,0],
  #[0,32,0,0,0,0,16,8,24],
  #[0,0,32,0,0,0,8,0,8],
  #[0,0,0,16,8,0,0,0,0],
  #[64,4,2,0,0,0,0,1,1],
  #[128,0,4,0,0,0,1,0,1],
  #[256,4,6,0,0,0,1,1,0]]
def starWitness : List (Nat × Nat × Nat × Nat) := [
  (0, 6, 6, 63),
  (0, 7, 7, 63),
  (0, 8, 8, 63),
  (1, 3, 7, 17),
  (1, 5, 2, 66),
  (2, 3, 6, 19),
  (2, 4, 7, 54),
  (2, 5, 1, 46),
  (3, 1, 5, 17),
  (3, 6, 4, 66),
  (3, 7, 3, 44),
  (3, 8, 4, 66),
  (3, 8, 3, 44),
  (4, 2, 5, 54),
  (4, 6, 3, 46),
  (4, 8, 3, 46),
  (5, 3, 4, 22),
  (5, 4, 3, 35),
  (6, 0, 6, 8),
  (6, 1, 2, 22),
  (6, 2, 1, 35),
  (6, 7, 0, 49),
  (6, 8, 0, 49),
  (7, 0, 7, 8),
  (7, 2, 2, 57),
  (7, 6, 0, 49),
  (7, 8, 0, 49),
  (8, 0, 8, 8),
  (8, 1, 2, 22),
  (8, 2, 2, 57),
  (8, 2, 1, 35),
  (8, 6, 0, 49),
  (8, 7, 0, 49)]

def ids := List.range 9

def codeEq (a b : Code) : Bool :=
  a.length == b.length && a.all (fun pair => b.any (equivalent pair))

/-- Two consecutive four-terminal patches closed cyclically on both rows. -/
def ringTwo (i j : Nat) : Bool :=
  [(1,4),(3,6),(5,0),(7,2)].foldl glue (some (0,flatten [i,j])) == some (1,[])

/-- On the four singleton facets choose one of (0,1),(0,2),(1,2). -/
def facetState (digit : Nat) := [0,1,3][digit%3]!

/-- The two child arcs have terminal lists (px,py,bx,by), (py,pz,cy,cz).
The four triangle port lists are (ab,bc,ac), (ab,ax,bx), (bc,by,cy),
(ac,az,cz). Joining matching labels leaves (px,pz,ax,az). -/
def starSewn (i j digits : Nat) : Option (Nat × Code) :=
  let choice := [i,j] ++ (List.range 4).map (fun n => facetState (digits / 3^n))
  [(1,4),(2,14),(3,17),(6,18),(7,22),(8,12),(9,16),(10,20)].foldl
    glue (some (0,flatten choice))


def outputCode (target : Nat) : Code :=
  let outside := [0,5,13,21]
  states[target]!.map fun (a,b) => (outside[a]!,outside[b]!)

def starJoin (i j target digits : Nat) : Bool :=
  match starSewn i j digits with
  | some (0,paths) => codeEq paths (outputCode target)
  | _ => false

theorem series_entries : ids.all (fun i => ids.all (fun j => ids.all (fun k =>
    (seriesTable[i]![j]!).testBit k == seriesOK i j k))) = true := by decide +kernel

theorem ring_entries : ids.all (fun i => ids.all (fun j =>
    (ringRows[i]!).testBit j == ringTwo i j)) = true := by decide +kernel

theorem star_witnesses : starWitness.all (fun (i,j,k,d) =>
    i < 9 && j < 9 && k < 9 && d < 81 && starJoin i j k d) = true := by decide +kernel

theorem star_entries : ids.all (fun i => ids.all (fun j => ids.all (fun k =>
    !(starTable[i]![j]!).testBit k || starWitness.any (fun (a,b,c,_) =>
      i == a && j == b && k == c)))) = true := by decide +kernel

/-- Conversely every degree-consistent assignment without an internal closed
component produces a listed pairing in the exact four-terminal table. -/
theorem no_omitted_star_state : ids.all (fun i => ids.all (fun j => (List.range 81).all (fun d =>
    match starSewn i j d with
    | some (0,paths) => ids.any fun k => (starTable[i]![j]!).testBit k && codeEq paths (outputCode k)
    | _ => true))) = true := by decide +kernel

def combine (table : Array (Array Nat)) (a b : Nat) : Nat :=
  ids.foldl (fun acc i =>
    if a.testBit i then ids.foldl (fun s j =>
      if b.testBit j then s ||| table[i]![j]! else s) acc else acc) 0

/-- State permutations for identity, pole reversal, rim reversal, both,
and transposition. Each entry is also checked on its terminal pairs. -/
def permutations : Array (Array Nat) :=
  #[#[0,1,2,3], #[2,3,0,1], #[1,0,3,2], #[3,2,1,0], #[0,2,1,3]]

def remap (p i j : Nat) : Bool :=
  let perm := permutations[p]!
  codeEq ((states[i]!).map fun (a,b) => (perm[a]!,perm[b]!)) (states[j]!)

def images : Array (Array Nat) := #[
  #[0,1,2,3,4,5,6,7,8], #[5,1,3,2,4,0,6,7,8],
  #[0,4,3,2,1,5,6,7,8], #[5,4,2,3,1,0,6,7,8],
  #[1,0,2,3,5,4,7,6,8]]

theorem relabeling : (List.range 5).all (fun p => ids.all (fun i =>
    remap p i (images[p]![i]!))) = true := by decide +kernel

def relabel (p s : Nat) : Nat :=
  ids.foldl (fun a i => if s.testBit i then a ||| (1 <<< images[p]![i]!) else a) 0

def window (s : Nat) := relabel 4 (combine seriesTable (relabel 4 s) 94)

def unaryClosed (family : List Nat) (a : Nat) : Bool :=
  (List.range 4).all (fun p => family.contains (relabel p a)) && family.contains (window a)

def seriesClosed (family : List Nat) (a b : Nat) : Bool :=
  let c := combine seriesTable a b
  family.contains c && family.contains (relabel 4 c)

theorem counts : ordinary.length = 11 ∧ seeds.length = 8 ∧ special.length = 38 ∧
    ordinary.Nodup ∧ seeds.Nodup ∧ special.Nodup ∧
    special.length*(ordinary.length+special.length) = 1862 := by decide +kernel

theorem seed_coverage : ordinary.all (fun a => ordinary.all (fun b =>
    seeds.contains (combine starTable a b))) = true ∧ seeds.all special.contains = true :=
  by decide +kernel

theorem ordinary_closed : ordinary.contains 94 = true ∧ ordinary.all (fun a =>
    unaryClosed ordinary a && ordinary.all (seriesClosed ordinary a)) = true := by decide +kernel

theorem special_closed : special.all (fun a =>
    unaryClosed special a && ordinary.all (fun b =>
      seriesClosed special a b && seriesClosed special b a)) = true := by decide +kernel

def close (a b : Nat) : Bool :=
  ids.any (fun i => a.testBit i && ids.any (fun j => b.testBit j && (ringRows[i]!).testBit j))

theorem all_closures : special.all (fun a => (ordinary ++ special).all (close a)) = true :=
  by decide +kernel

private theorem close_sound {a b : Nat} (accept : close a b = true) :
    ∃ i ∈ ids, ∃ j ∈ ids, a.testBit i = true ∧ b.testBit j = true ∧ ringTwo i j = true := by
  obtain ⟨i, hi, bits⟩ := List.any_eq_true.mp accept
  simp only [Bool.and_eq_true] at bits
  obtain ⟨ai, rest⟩ := bits
  obtain ⟨j, hj, bits'⟩ := List.any_eq_true.mp rest
  simp only [Bool.and_eq_true] at bits'
  obtain ⟨bj, ring⟩ := bits'
  have eq := List.all_eq_true.mp (List.all_eq_true.mp ring_entries i hi) j hj
  exact ⟨i,hi,j,hj,ai,bj,(beq_iff_eq.mp eq).symm.trans ring⟩

/-- Each reachable pair has actual member states gluing to one closed component. -/
theorem one_circuit {a b : Nat} (ha : a ∈ special) (hb : b ∈ ordinary ++ special) :
    ∃ i ∈ ids, ∃ j ∈ ids, a.testBit i = true ∧ b.testBit j = true ∧ ringTwo i j = true :=
  close_sound (List.all_eq_true.mp (List.all_eq_true.mp all_closures a ha) b hb)

namespace Separated

def arcs := [94,222,223,243,247,251,254,255]
def pinchArcs := [222,223,243,247,251,254,255]
def events := [94,205,207,221,223,236,237,238,239,243,247,251,252,253,254,255]
def gaps := [94,222,243]
def longGaps := [222,243]
def followed (a b : Nat) := combine seriesTable a b

/-- n+1 ordinary columns. -/
def run : Nat → Nat
  | 0 => 94
  | n+1 => followed (run n) 94

private theorem long_member (n : Nat) : run (n+1) ∈ longGaps := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h : longGaps.all (fun g => longGaps.contains (followed g 94)) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ ih)

private theorem gap_member (n : Nat) : run n ∈ gaps := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    have h : longGaps.all gaps.contains = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ (long_member n))

inductive Form | arc | pinchArc | event

def family : Form → List Nat
  | .arc => arcs
  | .pinchArc => pinchArcs
  | .event => events

def decorate (a e g : Nat) := followed (followed a e) g

/-- Positive gaps separate successive events. A bare pinch complement has
at least two columns. Arbitrarily nested windows, pinches and isolated
triple-spoke centers are allowed by this finite-tree grammar. -/
inductive Generated : Form → Nat → Prop
  | bare (n : Nat) : Generated .arc (run n)
  | barePinch (n : Nat) : Generated .pinchArc (run (n+1))
  | add {a e} : Generated .arc a → Generated .event e → (n : Nat) →
      Generated .arc (decorate a e (run n))
  | addPinch {a e} : Generated .arc a → Generated .event e → (n : Nat) →
      Generated .pinchArc (decorate a e (run n))
  | windowAt {a} : Generated .arc a → (p : Fin 4) → Generated .event (relabel p (window a))
  | pinchAt {a} : Generated .pinchArc a → (p : Fin 4) → Generated .event (relabel p (relabel 4 a))
  | starAt {a b} : Generated .arc a → Generated .arc b → (p : Fin 4) →
      Generated .event (relabel p (combine starTable a b))

def reflectedEvent (e : Nat) := (List.range 4).all (fun p => events.contains (relabel p e))

theorem transitions :
    gaps.all arcs.contains = true ∧ longGaps.all pinchArcs.contains = true ∧
    arcs.all (fun a => events.all (fun e => gaps.all (fun g =>
      arcs.contains (decorate a e g) && pinchArcs.contains (decorate a e g)))) = true ∧
    arcs.all (fun a => reflectedEvent (window a)) = true ∧
    pinchArcs.all (fun a => reflectedEvent (relabel 4 a)) = true ∧
    arcs.all (fun a => arcs.all (fun b => reflectedEvent (combine starTable a b))) = true :=
  by decide +kernel

private theorem reflected {e : Nat} (good : reflectedEvent e = true) (p : Fin 4) :
    relabel p e ∈ events :=
  List.contains_iff_mem.mp (List.all_eq_true.mp good _ (List.mem_range.mpr p.isLt))

theorem grammar_closed {k : Form} {v : Nat} (h : Generated k v) : v ∈ family k := by
  obtain ⟨base, longBase, composed, win, turn, star⟩ := transitions
  have combined {a e : Nat} (aa : a ∈ arcs) (ee : e ∈ events) (n : Nat) :
      decorate a e (run n) ∈ arcs ∧ decorate a e (run n) ∈ pinchArcs := by
    have row := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp composed a aa) e ee) _ (gap_member n)
    simpa using row
  induction h with
  | bare n => exact List.contains_iff_mem.mp (List.all_eq_true.mp base _ (gap_member n))
  | barePinch n => exact List.contains_iff_mem.mp (List.all_eq_true.mp longBase _ (long_member n))
  | add _ _ n ih jh => exact (combined ih jh n).1
  | addPinch _ _ n ih jh => exact (combined ih jh n).2
  | windowAt _ p ih => exact reflected (List.all_eq_true.mp win _ ih) p
  | pinchAt _ p ih => exact reflected (List.all_eq_true.mp turn _ ih) p
  | starAt _ _ p ih jh =>
    exact reflected (List.all_eq_true.mp (List.all_eq_true.mp star _ ih) _ jh) p

theorem root_table : arcs.Nodup ∧ events.Nodup ∧ arcs.length = 8 ∧ events.length = 16 ∧
    events.all (fun e => arcs.all (close e)) = true := by decide +kernel

/-- One circuit for a generated root of any finite size; this is an abstract
port theorem. Decomposition of a geometric mesh into the grammar is external. -/
theorem root_circuit {e a : Nat} (he : Generated .event e) (ha : Generated .arc a) :
    ∃ i ∈ ids, ∃ j ∈ ids, e.testBit i = true ∧ a.testBit j = true ∧ ringTwo i j = true :=
  close_sound (List.all_eq_true.mp (List.all_eq_true.mp root_table.2.2.2.2 e
    (grammar_closed he)) a (grammar_closed ha))

#print axioms grammar_closed
#print axioms root_circuit
end Separated

#print axioms one_circuit
#print axioms star_witnesses
#print axioms no_omitted_star_state
#print axioms star_entries
#print axioms special_closed
#print axioms all_closures
end StarContacts
