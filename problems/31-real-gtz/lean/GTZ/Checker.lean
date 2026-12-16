import GTZ.Facets

/-! A proof tree for the ordered real chart. Multipliers are natural
numbers. Linear combinations must cancel coefficient by coefficient.
At a fork both children are checked, including their common boundary. -/
namespace GTZ.Cert
open Pack

inductive Row where
  | fixed (f : Facet)
  | lo (i : Index)
  | hi (i : Index)
  | secant (i : Index)
  | tangent (i : Index) (m : ℤ)
  | cof (k : Fin 9) (h t u : Bool)
  | det (k : Fin 3) (h t u v : Bool)

def row (x : Domain) : Row → Code
  | .fixed f => Facet.code x f
  | .lo i => line i (x.lo i)
  | .hi i => zero.sub (line i (x.hi i))
  | .secant i => sec x i
  | .tangent i m => tan i m
  | .cof k h t u => cofPlane x k h t u
  | .det k h t u v => detPlane x k h t u v

abbrev Combination := List (Row × ℕ)

def total (x : Domain) : Combination → Code
  | [] => zero
  | (a,k) :: rest => ((row x a).mul k).add (total x rest)

def cancels (c : Code) : Bool := decide (c.val = 0 ∧ c.mass < radix)

structure Cut where
  i : Index
  high : Bool
  m : ℤ

def Cut.apply (c : Cut) (x : Domain) : Domain :=
  if c.high then { x with hi := fun j => if j = c.i then c.m else x.hi j }
  else { x with lo := fun j => if j = c.i then c.m else x.lo j }

def Cut.good (c : Cut) (p : Vector20) : Prop :=
  if c.high then (D:ℝ) * p c.i ≤ c.m else (c.m:ℝ) ≤ (D:ℝ) * p c.i

def Cut.test (c : Cut) (x : Domain) (w : Combination) :=
  let v := (line c.i c.m).mul 18446744073709551616
  cancels (if c.high then (total x w).add v else (total x w).sub v)

abbrev Batch := List (Cut × Combination)

def update (x : Domain) : Batch → Domain
  | [] => x
  | (c,_) :: rest => c.apply (update x rest)

def checkBatch (x : Domain) (b : Batch) := b.all fun cw => cw.1.test x cw.2

def assumeScore (x : Domain) (i : Index) :=
  { x with yes := fun j => if j = i then true else x.yes j }

def assumeBoth (x : Domain) (i : Index) :=
  { x with no := fun j => if j = i then true else x.no j }

inductive Tree where
  | leaf (w : Combination)
  | tighten (b : Batch) (next : Tree)
  | split (i : Index) (m : ℤ) (left right : Tree)
  | cases (i : Index) (first second : Tree)

def check (x : Domain) : Tree → Bool
  | .leaf w => cancels ((total x w).add (Q 0))
  | .tighten b t => checkBatch x b && check (update x b) t
  | .split i m l r =>
      check (Cut.apply ⟨i,true,m⟩ x) l && check (Cut.apply ⟨i,false,m⟩ x) r
  | .cases i l r => check (assumeScore x i) l && check (assumeBoth x i) r

variable {p : Vector20} {x : Domain}

theorem row_valid (hp : Candidate p) (hx : Holds x p) (a : Row) : Valid p (row x a) := by
  cases a with
  | fixed f => exact facet_valid hp hx f
  | lo i => exact ⟨_,line_rep hp.hc i _,sub_nonneg.mpr (hx.lo i)⟩
  | hi i => exact ⟨_,(rep_zero _).sub (line_rep hp.hc i _),
      sub_nonneg.mpr (sub_nonpos.mpr (hx.hi i))⟩
  | secant i => exact sec_valid hp.hc hx i
  | tangent i m => exact tan_valid hp.hc i m
  | cof k h t u => exact cof_valid hp.hc hx k h t u
  | det k h t u v => exact det_valid hp.hc hx k h t u v

theorem total_valid (hp : Candidate p) (hx : Holds x p) (w : Combination) :
    Valid p (total x w) := by
  induction w with
  | nil => exact ⟨_,rep_zero _,le_rfl⟩
  | cons pair rest ih =>
    obtain ⟨a,k⟩ := pair
    obtain ⟨u,hu,hu0⟩ := row_valid hp hx a
    obtain ⟨v,hv,hv0⟩ := ih
    exact ⟨_,(hu.mul k).add hv,add_nonneg (mul_nonneg hu0 (by positivity)) hv0⟩

theorem vanish {a : Code} {t : ℝ} (h : Rep (weight p) a t) (e : cancels a = true) : t = 0 :=
  have z : a.val = 0 ∧ a.mass < radix := of_decide_eq_true e
  h.sound z.1 z.2

theorem cut_test (hp : Candidate p) (hx : Holds x p) (c : Cut) (w : Combination)
    (h : c.test x w = true) : c.good p := by
  obtain ⟨u,hu,hu0⟩ := total_valid hp hx w
  have hr := (line_rep hp.hc c.i c.m).mul 18446744073709551616
  unfold Cut.test at h
  unfold Cut.good
  by_cases he : c.high = true
  · rw [if_pos he]
    have hz := vanish (hu.add hr) (by simpa only [if_pos he] using h)
    norm_num at hz
    linarith
  · rw [if_neg he]
    have hz := vanish (hu.sub hr) (by simpa only [if_neg he] using h)
    norm_num at hz
    linarith

theorem apply_good (hx : Holds x p) {c : Cut} (h : c.good p) : Holds (c.apply x) p := by
  unfold Cut.good at h
  unfold Cut.apply
  split
  next he =>
    rw [if_pos he] at h
    exact ⟨hx.lo,fun j => by
      change _ ≤ ((if j = c.i then c.m else x.hi j : ℤ) : ℝ)
      split
      next e => exact e.symm ▸ h
      next => exact hx.hi j, hx.yes,hx.no⟩
  next he =>
    rw [if_neg he] at h
    exact ⟨fun j => by
      change ((if j = c.i then c.m else x.lo j : ℤ) : ℝ) ≤ _
      split
      next e => exact e.symm ▸ h
      next => exact hx.lo j, hx.hi,hx.yes,hx.no⟩

theorem batch_valid (hp : Candidate p) (hx : Holds x p) {b : Batch}
    (h : checkBatch x b = true) : Holds (update x b) p := by
  induction b with
  | nil => exact hx
  | cons pair rest ih =>
    obtain ⟨c,w⟩ := pair
    simp only [checkBatch,List.all_cons,Bool.and_eq_true] at h
    exact apply_good (ih h.2) (cut_test hp hx c w h.1)

def Closed (x : Domain) : Prop := ∀ p, Candidate p → Holds x p → False

theorem branch (i : Index) (m : ℤ) (hl : Closed (Cut.apply ⟨i,true,m⟩ x))
    (hr : Closed (Cut.apply ⟨i,false,m⟩ x)) : Closed x :=
  fun p hp hx => (le_total ((D:ℝ)*p i) (m:ℝ)).elim
    (fun h => hl p hp (apply_good hx h)) (fun h => hr p hp (apply_good hx h))

theorem alternatives (i : Index) (hl : Closed (assumeScore x i))
    (hr : Closed (assumeBoth x i)) : Closed x := by
  intro p hp hx
  by_cases h : scoreAt (squares p) i ≤ 0
  · apply hl p hp
    refine ⟨hx.lo,hx.hi,?_,hx.no⟩
    intro j hj
    by_cases e : j = i
    · subst j
      exact h
    exact hx.yes j (by simpa only [assumeScore,if_neg e] using hj)
  · apply hr p hp
    refine ⟨hx.lo,hx.hi,hx.yes,?_⟩
    intro j hj
    by_cases e : j = i
    · subst j
      have ha := hp.hf i
      unfold Admissible at ha
      rw [← score_formula] at ha
      exact ⟨ha.resolve_left h, (lt_of_not_ge h).le⟩
    exact hx.no j (by simpa only [assumeBoth,if_neg e] using hj)

theorem tighten {b : Batch} (h : checkBatch x b = true) (ht : Closed (update x b)) : Closed x :=
  fun p hp hx => ht p hp (batch_valid hp hx h)

theorem sound (t : Tree) (h : check x t = true) : Closed x := by
  induction t generalizing x with
  | leaf w =>
    intro p hp hx
    obtain ⟨v,hv,hv0⟩ := total_valid hp hx w
    have hz := vanish (hv.add (unit_code hp.hc)) h
    linarith
  | tighten b t ih =>
    have hw := Bool.and_eq_true_iff.mp (show (checkBatch x b && check (update x b) t) = true from h)
    exact tighten hw.1 (ih hw.2)
  | split i m l r il ir =>
    rw [check,Bool.and_eq_true] at h
    exact branch i m (il h.1) (ir h.2)
  | cases i l r il ir =>
    rw [check,Bool.and_eq_true] at h
    exact alternatives i (il h.1) (ir h.2)

theorem cover (h : Closed initial) : BoxCover := by
  intro p hc hb hf ho
  by_contra hn
  have hp : Candidate p := ⟨hc,hb,ho,hf,hn⟩
  exact h p hp (initial_holds hp)

end GTZ.Cert
