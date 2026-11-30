import Std

/-!
A noncrossing matching on an ordered page is uniquely determined by the
active positions and their opening/closing events. The active positions may
omit endpoints where the physical row has no incidence on this page.
-/

namespace MapFolding.LongitudinalCode

structure Matching where
  active : Nat → Prop
  mate : Nat → Nat
  mate_active : ∀ {a}, active a → active (mate a)
  mate_mate : ∀ {a}, active a → mate (mate a) = a
  mate_ne : ∀ {a}, active a → mate a ≠ a
  noncrossing : ∀ {a b}, active a → active b →
    a < b → b < mate a → mate a < mate b → False

def Matching.Opens (m : Matching) (a : Nat) : Prop :=
  m.active a ∧ a < m.mate a

def Matching.Closes (m : Matching) (a : Nat) : Prop :=
  m.active a ∧ m.mate a < a

theorem Matching.open_mate (m : Matching) {c} (h : m.Closes c) :
    m.Opens (m.mate c) := by
  refine ⟨m.mate_active h.1, ?_⟩
  rw [m.mate_mate h.1]
  exact h.2

theorem Matching.close_mate (m : Matching) {a} (h : m.Opens a) :
    m.Closes (m.mate a) := by
  refine ⟨m.mate_active h.1, ?_⟩
  rw [m.mate_mate h.1]
  exact h.2

/-- Closing rank c uses the most recent still-unmatched opener. Every
opener strictly between the matched opener and c already closed before c. -/
theorem Matching.lifo (m : Matching) {c b}
    (closing : m.Closes c) (opening : m.Opens b)
    (later : m.mate c < b) (earlier : b < c) : m.mate b < c := by
  have left := m.open_mate closing
  have closes := m.mate_mate closing.1
  have noLater : ¬ c < m.mate b := by
    intro tooLate
    exact m.noncrossing left.1 opening.1 later (by simpa only [closes] using earlier)
      (by simpa only [closes] using tooLate)
  have notEqual : m.mate b ≠ c := by
    intro equal
    have twice := m.mate_mate opening.1
    rw [equal] at twice
    omega
  omega

def SameEvents (m n : Matching) : Prop :=
  (∀ a, m.active a ↔ n.active a) ∧ (∀ a, m.Opens a ↔ n.Opens a)

private theorem closes_of_events {m n : Matching} (same : SameEvents m n)
    {a : Nat} (closing : m.Closes a) : n.Closes a := by
  have active := (same.1 a).mp closing.1
  have nonfixed := n.mate_ne active
  refine ⟨active, ?_⟩
  by_cases later : a < n.mate a
  · have opens := (same.2 a).mpr ⟨active, later⟩
    have tooEarly := closing.2
    have tooLate := opens.2
    omega
  · omega

private theorem SameEvents.symm {m n : Matching} (same : SameEvents m n) : SameEvents n m :=
  ⟨fun a => (same.1 a).symm, fun a => (same.2 a).symm⟩

private theorem no_earlier_choice {m n : Matching} (same : SameEvents m n)
    {c : Nat} (mc : m.Closes c) (nc : n.Closes c)
    (prior : ∀ t, t < c → m.Closes t → m.mate t = n.mate t)
    (different : m.mate c < n.mate c) : False := by
  have nb := n.open_mate nc
  have mb := (same.2 _).mpr nb
  have before := m.lifo mc mb different nc.2
  have earlierChoice := prior _ before (m.close_mate mb)
  rw [m.mate_mate mb.1] at earlierChoice
  have dActive := (same.1 _).mp (m.mate_active mb.1)
  have twice := n.mate_mate dActive
  rw [← earlierChoice, n.mate_mate nc.1] at twice
  omega

/-- The opening and closing events uniquely fix the mate of every closer. -/
theorem closing_mate_unique {m n : Matching} (same : SameEvents m n)
    (c : Nat) (closing : m.Closes c) : m.mate c = n.mate c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    have nc := closes_of_events same closing
    rcases Nat.lt_trichotomy (m.mate c) (n.mate c) with earlier | eq | later
    · exact False.elim (no_earlier_choice same closing nc ih earlier)
    · exact eq
    · exact False.elim (no_earlier_choice same.symm nc closing
        (fun t h close => (ih t h (closes_of_events same.symm close)).symm) later)

/-- A valid matching can be recovered from its events on all active ranks. -/
theorem active_mate_unique {m n : Matching} (same : SameEvents m n)
    {a : Nat} (active : m.active a) : m.mate a = n.mate a := by
  rcases Nat.lt_trichotomy (m.mate a) a with earlier | eq | later
  · exact closing_mate_unique same a ⟨active, earlier⟩
  · exact False.elim (m.mate_ne active eq)
  · have nextClose := m.close_mate (a := a) ⟨active, later⟩
    have agreed := closing_mate_unique same _ nextClose
    rw [m.mate_mate active] at agreed
    have activeNext := (same.1 _).mp nextClose.1
    have twice := n.mate_mate activeNext
    rw [← agreed] at twice
    exact twice.symm

/-- The two longitudinal pages are independent for decoding their matchings. -/
theorem two_page_mate_unique (first second : Bool → Matching)
    (same : ∀ page, SameEvents (first page) (second page)) :
    ∀ page rank, (first page).active rank → (first page).mate rank = (second page).mate rank :=
  fun page _ active => active_mate_unique (same page) active

/-- After decoding the two page matchings, the rank of the first physical
cell determines the entire row. The page of the step from column i is
the parity of i. The same argument applies separately to each row. -/
theorem row_path_unique (first second : Bool → Matching)
    (same : ∀ page, SameEvents (first page) (second page))
    (left right : Nat → Nat) (width : Nat) (start : left 0 = right 0)
    (stepsLeft : ∀ i, i+1 < width →
      (first (i % 2 == 1)).active (left i) ∧
      (first (i % 2 == 1)).mate (left i) = left (i+1))
    (stepsRight : ∀ i, i+1 < width → (second (i % 2 == 1)).mate (right i) = right (i+1)) :
    ∀ i, i < width → left i = right i := by
  intro i
  induction i with
  | zero => intro _; exact start
  | succ i ih =>
    intro bound
    obtain ⟨active, follows⟩ := stepsLeft i bound
    have prior := ih (by omega)
    calc
      left (i+1) = (first (i % 2 == 1)).mate (left i) := follows.symm
      _ = (second (i % 2 == 1)).mate (left i) := two_page_mate_unique first second same _ _ active
      _ = right (i+1) := by rw [prior, stepsRight i bound]

end MapFolding.LongitudinalCode
