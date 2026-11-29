import Std

namespace SignedCycle

def parity : List Bool → Bool
  | [] => false
  | bit :: bits => bit ^^ parity bits

/-- An edge is labeled by its proposed error bit and its prescribed sign bit. -/
def increments (edges : List (Bool × Bool)) : List Bool :=
  edges.map fun (error, sign) => error ^^ sign

/-- The walk records the state after each edge, including the return state. -/
def walk (start : Bool) : List Bool → List Bool
  | [] => []
  | bit :: bits => (start ^^ bit) :: walk (start ^^ bit) bits

def endpoint (start : Bool) : List Bool → Bool
  | [] => start
  | vertex :: vertices => endpoint vertex vertices

/-- Check every edge equation, starting at the chosen anchoring bit. -/
def realizes (start : Bool) : List Bool → List Bool → Prop
  | [], [] => True
  | bit :: bits, vertex :: vertices =>
      (start ^^ vertex) = bit ∧ realizes vertex bits vertices
  | _, _ => False

/-- The signed error equation on each edge of the walk. -/
def realizesErrors (start : Bool) : List (Bool × Bool) → List Bool → Prop
  | [], [] => True
  | (error, sign) :: edges, vertex :: vertices =>
      (start ^^ vertex ^^ sign) = error ∧ realizesErrors vertex edges vertices
  | _, _ => False

theorem realizesErrors_iff (start : Bool) (edges : List (Bool × Bool))
    (vertices : List Bool) :
    realizesErrors start edges vertices ↔ realizes start (increments edges) vertices := by
  induction edges generalizing start vertices with
  | nil => cases vertices <;> simp [realizesErrors, realizes, increments]
  | cons edge edges ih =>
    rcases edge with ⟨error, sign⟩
    cases vertices with
    | nil => simp [realizesErrors, realizes, increments]
    | cons vertex vertices =>
      have hedge : (start ^^ vertex ^^ sign) = error ↔
          (start ^^ vertex) = (error ^^ sign) := by
        cases start <;> cases vertex <;> cases sign <;> cases error <;> decide
      change (_ ∧ realizesErrors vertex edges vertices) ↔
        (_ ∧ realizes vertex (increments edges) vertices)
      rw [hedge, ih]

theorem walk_length (start : Bool) (bits : List Bool) :
    (walk start bits).length = bits.length := by
  induction bits generalizing start with
  | nil => rfl
  | cons bit bits ih => simp [walk, ih]

theorem realizes_iff_eq_walk (start : Bool) (bits vertices : List Bool) :
    realizes start bits vertices ↔ vertices = walk start bits := by
  induction bits generalizing start vertices with
  | nil => cases vertices <;> simp [realizes, walk]
  | cons bit bits ih =>
    cases vertices with
    | nil => simp [realizes, walk]
    | cons vertex vertices =>
      have hnext : (start ^^ vertex) = bit ↔ vertex = (start ^^ bit) := by
        cases start <;> cases vertex <;> cases bit <;> decide
      simp only [realizes, walk, List.cons.injEq, hnext]
      constructor
      · rintro ⟨rfl, htail⟩
        exact ⟨rfl, (ih _ _).mp htail⟩
      · rintro ⟨rfl, htail⟩
        exact ⟨rfl, (ih _ _).mpr htail⟩

theorem endpoint_walk (start : Bool) (bits : List Bool) :
    endpoint start (walk start bits) = (start ^^ parity bits) := by
  induction bits generalizing start with
  | nil => simp [walk, endpoint, parity]
  | cons bit bits ih =>
    rw [walk, endpoint, ih, parity, Bool.xor_assoc]

theorem parity_increments (edges : List (Bool × Bool)) :
    parity (increments edges) = (parity (edges.map Prod.fst) ^^ parity (edges.map Prod.snd)) := by
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
    rcases edge with ⟨error, sign⟩
    simp only [increments, List.map_cons, parity] at ih ⊢
    rw [ih]
    cases error <;> cases sign <;> cases parity (edges.map Prod.fst) <;>
      cases parity (edges.map Prod.snd) <;> decide

/-- At a fixed first bit, the edge labels have exactly one closed walk when
    their error and sign parities agree. The last state duplicates the first. -/
theorem closed_realization_iff (start : Bool) (edges : List (Bool × Bool))
    (vertices : List Bool) :
    (realizes start (increments edges) vertices ∧ endpoint start vertices = start) ↔
      parity (edges.map Prod.fst) = parity (edges.map Prod.snd) ∧
      vertices = walk start (increments edges) := by
  rw [realizes_iff_eq_walk]
  constructor
  · rintro ⟨rfl, hclose⟩
    rw [endpoint_walk, parity_increments] at hclose
    have hzero := Bool.xor_right_inj.mp (hclose.trans (Bool.xor_false start).symm)
    have hsame := Bool.xor_right_inj.mp (hzero.trans (Bool.xor_self _).symm)
    exact ⟨hsame.symm, rfl⟩
  · rintro ⟨hparity, rfl⟩
    simp [endpoint_walk, parity_increments, hparity]

/-- With the first bit free, agreeing parities give precisely two distinct
    witnesses, one of each first bit. Differing parities give none. -/
theorem witnesses_iff (edges : List (Bool × Bool)) (witness : Bool × List Bool) :
    (realizesErrors witness.1 edges witness.2 ∧
      endpoint witness.1 witness.2 = witness.1) ↔
      parity (edges.map Prod.fst) = parity (edges.map Prod.snd) ∧
      (witness = (false, walk false (increments edges)) ∨
        witness = (true, walk true (increments edges))) := by
  rcases witness with ⟨start, vertices⟩
  rw [realizesErrors_iff, closed_realization_iff]
  cases start <;> simp

theorem witnesses_distinct (edges : List (Bool × Bool)) :
    (false, walk false (increments edges)) ≠ (true, walk true (increments edges)) := by
  intro h
  exact Bool.noConfusion (congrArg Prod.fst h)

-- Error word (1, 1, 1) and sign word (1, 0, 0) give two witnesses.
example :
    (realizesErrors false [(true, true), (true, false), (true, false)]
      [false, true, false] ∧ endpoint false [false, true, false] = false) ∧
    (realizesErrors true [(true, true), (true, false), (true, false)]
      [true, false, true] ∧ endpoint true [true, false, true] = true) := by simp [realizesErrors, endpoint]

-- Error word (1, 0, 0) with zero signs cannot close.
example (start : Bool) (vertices : List Bool) :
    ¬ (realizesErrors start [(true, false), (false, false), (false, false)] vertices ∧
      endpoint start vertices = start) := by
  intro h
  have hparity := ((witnesses_iff
    [(true, false), (false, false), (false, false)] (start, vertices)).mp h).1
  exact Bool.noConfusion hparity

end SignedCycle

#print axioms SignedCycle.witnesses_iff
#print axioms SignedCycle.witnesses_distinct
