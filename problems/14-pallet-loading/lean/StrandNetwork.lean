import StrandIncrement

/-!
A network of slabs can impose directed implications between endpoint
comparisons. Equality uses both directions. An implication from True is a
positive seed, and an implication to False is a forbidden endpoint. A direct
True-to-False conflict is handled before this representation.
-/
namespace PalletLoading.Strands

def point (a b t : ℕ) : Bits := fun i j k => i = a ∧ j = b ∧ k = t

theorem Reach.source {m w n i j k : ℕ} {p : ℤ} {c : Calendar} {s : Bits}
    (h : Reach m w n p c s i j k) :
    ∃ a b t, s a b t ∧ Reach m w n p c (point a b t) i j k := by
  induction h with
  | start ha hb hk hs => exact ⟨_,_,_,hs,.start ha hb hk ⟨rfl,rfl,rfl⟩⟩
  | stepI h _ ih =>
    obtain ⟨a,b,t,hs,hr⟩ := ih
    exact ⟨a,b,t,hs,.stepI h hr⟩
  | stepJ h _ ih =>
    obtain ⟨a,b,t,hs,hr⟩ := ih
    exact ⟨a,b,t,hs,.stepJ h hr⟩
  | next hk hc _ ih =>
    obtain ⟨a,b,t,hs,hr⟩ := ih
    exact ⟨a,b,t,hs,.next hk hc hr⟩
  | prev hc _ ih =>
    obtain ⟨a,b,t,hs,hr⟩ := ih
    exact ⟨a,b,t,hs,.prev hc hr⟩

structure Shape where
  m : ℕ
  w : ℕ
  n : ℕ
  p : ℤ
  l : ℤ
  c : Calendar
  hp : 0 < p

namespace Shape

def closed (d : Shape) (f : Bits) : Prop := Valid d.m d.w d.n d.p (leftCal d.l d.c) f
def search (d : Shape) (s : Bits) : Bits := Reach d.m d.w d.n d.p (leftCal d.l d.c) s
def ends (d : Shape) (s : Bits) : Prop := ∀ i j k, s i j k → k = 0 ∨ k = d.n

/-- Read two endpoint truth sets as initial tables of zeros and ones. -/
noncomputable def initial (s : Bits) (k : ℕ) : Table := by
  classical
  exact fun i j => if s i j k then 1 else 0

theorem bounded (d : Shape) (s : Bits) (k : ℕ) : Bounded d.m d.w d.n (initial s k) := by
  intro i j _ _
  unfold initial
  split <;> omega

theorem initial_iff {d : Shape} {s : Bits} (h : d.ends s) {i j k : ℕ} (hk : k ≤ d.n) :
    visible d.n (initial s 0) (initial s d.n) i j k ↔ s i j k := by
  unfold visible initial
  constructor
  · rintro (hl|hr)
    · split at hl
      · rwa [show k = 0 by omega]
      · omega
    · split at hr
      · rwa [show k = d.n by omega]
      · omega
  · intro hs
    rcases h i j k hs with h0|h1
    · left
      rw [h0] at hs ⊢
      simp [hs]
    · right
      rw [h1] at hs ⊢
      simp [hs]

noncomputable def finish (d : Shape) (s : Bits) : Bits :=
  before d.n (forward d.n d.p d.l d.c (initial s 0))
    (backward d.n d.p d.l d.c (initial s d.n))

theorem finish_closed (d : Shape) (s : Bits) : d.closed (d.finish s) :=
  before_valid (two_valid _ _ d.hp (d.bounded s 0) (d.bounded s d.n))

theorem finish_endpoint {d : Shape} {s : Bits} {i j k : ℕ} (hs : d.ends s)
    (ha : i < d.m) (hb : j < d.w) (hk : k = 0 ∨ k = d.n) :
    d.finish s i j k ↔ d.search s i j k := by
  unfold finish search
  rw [before_ends hk, two_iff d.hp (d.bounded s 0) (d.bounded s d.n) ha hb (by omega)]
  constructor
  · apply Reach.forced Reach.valid
    intro x y t hx hy ht h
    exact .start hx hy ht ((initial_iff hs ht).mp h)
  · apply Reach.forced Reach.valid
    intro x y t hx hy ht h
    exact .start hx hy ht ((initial_iff hs ht).mpr h)

theorem finish_unique {d : Shape} {s : Bits} {i j k q : ℕ} (hk : k < d.n) (hq : q < d.n)
    (a : Change (d.finish s) i j k) (b : Change (d.finish s) i j q) : k = q :=
  before_unique hk hq a b

end Shape

structure Port {A : Type} (D : A → Shape) where
  slab : A
  i : ℕ
  j : ℕ
  right : Bool
  hi : i < (D slab).m
  hj : j < (D slab).w

variable {A : Type} {D : A → Shape}

def Port.time (e : Port D) := if e.right then (D e.slab).n else 0

theorem Port.end_time (e : Port D) : e.time = 0 ∨ e.time = (D e.slab).n := by
  unfold Port.time
  split <;> simp

def readPort (F : A → Bits) (e : Port D) : Prop := F e.slab e.i e.j e.time

def localSeeds (X : Port D → Prop) (a : A) : Bits :=
  fun i j k => ∃ e, e.slab = a ∧ X e ∧ point e.i e.j e.time i j k

theorem seeds_ends (X : Port D → Prop) (a : A) : (D a).ends (localSeeds X a) := by
  rintro i j k ⟨e,rfl,_,_,_,rfl⟩
  exact e.end_time

/-- A local arc of the compressed endpoint graph, defined by one comparison
    at one end and tested at an endpoint using only the two sweeps. -/
def localArc (q e : Port D) : Prop :=
  q.slab = e.slab ∧ (D e.slab).finish (point q.i q.j q.time) e.i e.j e.time

theorem localArc_iff {q e : Port D} :
    localArc q e ↔ q.slab = e.slab ∧ (D e.slab).search (point q.i q.j q.time) e.i e.j e.time := by
  have hh (he : q.slab = e.slab) : (D e.slab).ends (point q.i q.j q.time) := by
    rintro i j k ⟨_,_,rfl⟩
    rw [←he]
    exact q.end_time
  exact ⟨fun h => ⟨h.1, (Shape.finish_endpoint (hh h.1) e.hi e.hj e.end_time).mp h.2⟩,
         fun h => ⟨h.1, (Shape.finish_endpoint (hh h.1) e.hi e.hj e.end_time).mpr h.2⟩⟩

/-- After any interleaving of calls, the keys reported to the global queue
    are exactly the local-arc successors of the endpoint seeds supplied so far. -/
theorem trace_port {e : Port D} {s : Bits} {lo hi : Table} {X : Port D → Prop}
    (h : Trace (D e.slab).m (D e.slab).w (D e.slab).n
      (D e.slab).p (D e.slab).l (D e.slab).c lo hi s)
    (hs : ∀ i j k, i < (D e.slab).m → j < (D e.slab).w → k ≤ (D e.slab).n →
      (s i j k ↔ localSeeds X e.slab i j k)) :
    (if e.right then 0 < hi e.i e.j else 0 < lo e.i e.j) ↔
      ∃ q, X q ∧ localArc q e := by
  have hk := (h.cert (D e.slab).hp).endpoint_keys e.hi e.hj
  have h0 : (if e.right then 0 < hi e.i e.j else 0 < lo e.i e.j) ↔
      (D e.slab).search s e.i e.j e.time := by
    unfold Port.time
    split
    · exact hk.2
    · exact hk.1
  rw [h0]
  constructor
  · intro hr
    have hex : (D e.slab).search (localSeeds X e.slab) e.i e.j e.time := by
      apply Reach.forced Reach.valid _ hr
      intro x y t hx hy ht hxy
      exact .start hx hy ht ((hs x y t hx hy ht).mp hxy)
    obtain ⟨a,b,t,⟨q,he,hq,ha,hb,ht⟩,hqpath⟩ := Reach.source hex
    rw [ha,hb,ht] at hqpath
    exact ⟨q,hq,localArc_iff.mpr ⟨he,hqpath⟩⟩
  · rintro ⟨q,hq,hqe⟩
    obtain ⟨he,hpath⟩ := localArc_iff.mp hqe
    apply Reach.forced Reach.valid _ hpath
    intro i j k ha hb hk hp
    exact .start ha hb hk ((hs i j k ha hb hk).mpr ⟨q,he,hq,hp⟩)

inductive Seen (start : Port D → Prop) (link : Port D → Port D → Prop) : Port D → Prop where
  | seed {e} : start e → Seen start link e
  | seam {q e} : Seen start link q → link q e → Seen start link e
  | slab {q e} : Seen start link q → localArc q e → Seen start link e

variable {start ban : Port D → Prop} {link : Port D → Port D → Prop}

structure Model (start ban : Port D → Prop) (link : Port D → Port D → Prop)
    (F : A → Bits) : Prop where
  closed : ∀ a, (D a).closed (F a)
  seeds : ∀ e, start e → readPort F e
  seams : ∀ q e, link q e → readPort F q → readPort F e
  avoids : ∀ e, ban e → ¬readPort F e

theorem Seen.forced {F : A → Bits} {e : Port D} (h : Model start ban link F)
    (he : Seen start link e) : readPort F e := by
  induction he with
  | seed hs => exact h.seeds _ hs
  | seam _ hs ih => exact h.seams _ _ hs ih
  | @slab q e _ hs ih =>
    obtain ⟨eq,hr⟩ := localArc_iff.mp hs
    apply Reach.forced (h.closed e.slab) _ hr
    rintro i j k _ _ _ ⟨rfl,rfl,rfl⟩
    rw [←eq]
    exact ih

noncomputable def complete (start : Port D → Prop) (link : Port D → Port D → Prop)
    (a : A) : Bits := (D a).finish (localSeeds (Seen start link) a)

theorem complete_endpoint (e : Port D) :
    readPort (complete start link) e ↔ Seen start link e := by
  unfold readPort complete
  rw [Shape.finish_endpoint (seeds_ends _ _) e.hi e.hj e.end_time]
  constructor
  · intro h
    obtain ⟨a,b,t,⟨q,he,hq,ha,hb,ht⟩,hr⟩ := Reach.source h
    rw [ha,hb,ht] at hr
    exact .slab hq (localArc_iff.mpr ⟨he,hr⟩)
  · intro h
    exact Reach.start e.hi e.hj (by have hh := e.end_time; omega) ⟨e,rfl,h,rfl,rfl,rfl⟩

theorem complete_model (hc : ∀ e, Seen start link e → ¬ban e) :
    Model start ban link (complete start link) where
  closed _ := Shape.finish_closed _ _
  seeds e h := (complete_endpoint e).mpr (.seed h)
  seams q e h hq := (complete_endpoint e).mpr (.seam ((complete_endpoint q).mp hq) h)
  avoids e h he := hc e ((complete_endpoint e).mp he) h

theorem network_iff :
    (∃ F, Model start ban link F) ↔ ∀ e, Seen start link e → ¬ban e := by
  constructor
  · rintro ⟨F,h⟩ e he hb
    exact h.avoids e hb (he.forced h)
  · intro h
    exact ⟨_,complete_model h⟩

theorem complete_unique {a : A} {i j k q : ℕ} (hk : k < (D a).n) (hq : q < (D a).n)
    (h : Change (complete start link a) i j k) (g : Change (complete start link a) i j q) :
    k = q := Shape.finish_unique hk hq h g

end PalletLoading.Strands
