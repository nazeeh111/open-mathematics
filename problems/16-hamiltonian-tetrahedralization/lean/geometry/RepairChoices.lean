import AngularCharges

/-!
The branch and charge argument for a family of witnesses at one
opening. A site has a cyclically numbered list of normalized positive
angles. The exterior gap of an open fan can be padded with extra
sectors, none of them used to test a spoke. The two sectors next to
an eligible edge are indexed by i and next n i.
-/

noncomputable section
open scoped Classical
open Finset

namespace AngularCharges
set_option maxHeartbeats 1000000

variable {V E T : Type}

structure Wheel where
  n : ℕ
  angle : ℕ → ℝ
  enough : 5 ≤ n
  pos : ∀ k < n, 0 < angle k
  total : ∑ k ∈ range n, angle k ≤ 2

/-- An edge has two endpoints. Eligible vertices may include one
specified corner. The consecutive relation is computed in the map. -/
structure MapData (V E T : Type) where
  ends : E → V × V
  eligible : V → Prop
  consecutiveAt : V → E → E → Prop
  repairs : T → Finset E

variable {G : MapData V E T}

def Incident (G : MapData V E T) (v : V) (e : E) : Prop :=
  v = (G.ends e).1 ∨ v = (G.ends e).2

/-- The geometric input records actual positive angles, their order,
and the fact that noneligible vertices cannot take a charge. -/
structure Drawing (G : MapData V E T) where
  fan : V → Wheel
  index : V → E → ℕ
  valid : ∀ v e, Incident G v e → index v e < (fan v).n
  distinct : ∀ v e d, Incident G v e → Incident G v d →
    index v e = index v d → e = d
  order : ∀ v e d, Incident G v e → Incident G v d →
    (index v e = next (fan v).n (index v d) ∨
     index v d = next (fan v).n (index v e)) → G.consecutiveAt v e d
  rim : ∀ v e, Incident G v e → ¬G.eligible v →
    (fan v).angle (index v e) + (fan v).angle (next (fan v).n (index v e)) < 1

def Strict (P : Drawing G) (e : E) : Prop :=
  ∀ v, Incident G v e →
    (P.fan v).angle (P.index v e) +
      (P.fan v).angle (next (P.fan v).n (P.index v e)) < 1

def Rejected (G : MapData V E T) (B : Finset T) (e : E) : Prop :=
  ∃ f ∈ B, e ∈ G.repairs f

/-- The pair condition and capacity at a site. If two different
edges are paid here, no third different edge can be paid here. -/
structure Payment (G : MapData V E T) (B : Finset T) where
  pay : E → V
  atEnd : ∀ e, Rejected G B e → Incident G (pay e) e
  allowed : ∀ e, Rejected G B e → G.eligible (pay e)
  near : ∀ e d, Rejected G B e → Rejected G B d → e ≠ d →
    pay e = pay d → G.consecutiveAt (pay e) e d
  capacity : ∀ e d c, Rejected G B e → Rejected G B d → Rejected G B c →
    e ≠ d → pay e = pay d → pay e = pay c → c = e ∨ c = d

variable {P : Drawing G} {B : Finset T}

/-- All sides of each blocked omission fail the strict angle test. -/
def Blocked (P : Drawing G) (B : Finset T) : Prop :=
  ∀ e, Rejected G B e → ¬ Strict P e

theorem assign (blocked : Blocked P B) : Nonempty (Payment G B) := by
  have choice (e : E) : ∃ v, Rejected G B e →
      Incident G v e ∧ Heavy (P.fan v).n (P.fan v).angle (P.index v e) := by
    by_cases h : Rejected G B e
    · have no := blocked e h
      unfold Strict at no
      simp only [Classical.not_forall, Classical.not_imp, not_lt] at no
      obtain ⟨v, inc, ge⟩ := no
      exact ⟨v, fun _ => ⟨inc, P.valid v e inc, ge⟩⟩
    · exact ⟨(G.ends e).1, fun yes => (h yes).elim⟩
  let a : E → V := fun e => Classical.choose (choice e)
  have info (e : E) (he : Rejected G B e) (v : V) (hv : v = a e) :
      Incident G v e ∧ Heavy (P.fan v).n (P.fan v).angle (P.index v e) := by
    subst v
    exact Classical.choose_spec (choice e) he
  refine ⟨⟨a, fun e he => (info e he _ rfl).1, ?_, ?_, ?_⟩⟩
  · intro e he
    obtain ⟨inc, _, ge⟩ := info e he _ rfl
    exact Classical.byContradiction fun no => not_le_of_lt (P.rim _ _ inc no) ge
  · intro e d he hd ne eq
    obtain ⟨u, x⟩ := info e he _ rfl
    obtain ⟨v, y⟩ := info d hd _ eq
    let w := P.fan (a e)
    apply P.order _ e d u v
    exact consecutive w.enough w.pos w.total x y
      (fun same => ne (P.distinct _ _ _ u v same))
  · intro e d c he hd hc ne eq eq'
    obtain ⟨u, x⟩ := info e he _ rfl
    obtain ⟨v, y⟩ := info d hd _ eq
    obtain ⟨s, z⟩ := info c hc _ eq'
    let w := P.fan (a e)
    have h := two_only w.enough w.pos w.total x y z
      (fun same => ne (P.distinct _ _ _ u v same))
    exact h.imp (P.distinct _ _ _ s u) (P.distinct _ _ _ s v)

/-- An inductive record of the choices of which omission fails.
Only the sets of omissions are needed once the witnesses are checked. -/
inductive Certificate (G : MapData V E T) (W : Finset (Finset T)) : Finset T → Prop
  | stop {B} : IsEmpty (Payment G B) → Certificate G W B
  | split {B M} : M ∈ W → (∀ f ∈ M, Certificate G W (insert f B)) → Certificate G W B

variable {W : Finset (Finset T)}

def Realizable (P : Drawing G) (M : Finset T) : Prop :=
  ∀ f ∈ M, ∃ e ∈ G.repairs f, Strict P e

theorem blocked_insert (failed : Blocked P B) {f : T}
    (bad : ∀ e ∈ G.repairs f, ¬Strict P e) : Blocked P (insert f B) := by
  rintro e ⟨g, hg, he⟩
  rcases mem_insert.mp hg with rfl | old
  · exact bad e he
  · exact failed e ⟨_, old, he⟩

theorem one_witness (h : Certificate G W B) (blocked : Blocked P B) :
    ∃ M ∈ W, Realizable P M := by
  induction h with
  | stop impossible =>
    obtain ⟨payment⟩ := assign blocked
    exact (impossible.false payment).elim
  | @split B M member _ ih =>
    by_cases ok : Realizable P M
    · exact ⟨M, member, ok⟩
    unfold Realizable at ok
    simp only [Classical.not_forall, Classical.not_imp, not_exists] at ok
    obtain ⟨f, hf, no⟩ := ok
    exact ih f hf (blocked_insert blocked (fun e he h => no e ⟨he, h⟩))

theorem choose_repairs (cert : Certificate G W ∅) (drawing : Drawing G) :
    ∃ M ∈ W, Realizable drawing M := by
  apply one_witness cert
  rintro e ⟨f, hf, _⟩
  simp at hf

#print axioms assign
#print axioms blocked_insert
#print axioms one_witness
#print axioms choose_repairs

end AngularCharges
