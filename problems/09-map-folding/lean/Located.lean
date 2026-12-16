import Endpoints
import PhysicalGrid

/-!
Syntactic subgraph conditions for the soundness proof. All terms in
Pattern and Located are cell IDs. They do not involve an order or require
inequalities to be transmitted. Restriction transports any valid global
order to all these local windows.
-/

namespace ThreeRows.Transmission
open Ports

def Pattern (Q q : Test) (input output : List Word) : Prop :=
  ∃ (loc page : Nat → Nat),
    (∀ i, i < q.size → loc i < Q.size) ∧
    (∀ i j, i < q.size → j < q.size → i ≠ j → loc i ≠ loc j) ∧
    (∀ e ∈ q.edges, (⟨loc e.a, loc e.b, page e.page⟩ : Arrow) ∈ Q.edges) ∧
    q.given.toList.map (ranks loc) = input.flatMap chain ∧
    q.broken.toList.map (List.map (ranks loc)) = output.map chain

variable {Q q : Test} {r : Rank} {u v : List Word}

private theorem touch_chain (r : Rank) (l : Word) :
    chain (l.map r) = (chain l).map (ranks r) := by
  induction l with
  | nil => rfl
  | cons x s ih =>
    cases s with
    | nil => rfl
    | cons y s =>
      change (r x, r y) :: chain ((y :: s).map r) = (r x, r y) :: (chain (y :: s)).map (ranks r)
      rw [ih]

private theorem touch_inputs (r : Rank) (l : List Word) :
    (l.map (List.map r)).flatMap chain = (l.flatMap chain).map (ranks r) := by
  induction l with
  | nil => rfl
  | cons x s ih => simp only [List.map_cons, List.flatMap_cons, touch_chain, ih, List.map_append]

private theorem touch_outputs (r : Rank) (l : List Word) :
    (l.map (List.map r)).map chain = (l.map chain).map (List.map (ranks r)) := by
  induction l with
  | nil => rfl
  | cons x s ih => simp only [List.map_cons, touch_chain, ih]

theorem Pattern.observe (locates : Pattern Q q u v) (h : Realizes Q r) :
    View q (u.map (List.map r)) (v.map (List.map r)) := by
  obtain ⟨loc,p,bd,inj,edge,given,missing⟩ := locates
  refine ⟨r ∘ loc,?_,?_,?_,?_,?_⟩
  · intro i j hi hj ne
    exact h.distinct _ _ (bd i hi) (bd j hj) (inj i j hi hj ne)
  · exact fun e he => h.arrows _ (edge e he)
  · exact fun e he f hf hp => h.page _ (edge e he) _ (edge f hf) (congrArg p hp)
  · rw [touch_inputs, ← given, List.map_map]
    rfl
  · rw [touch_outputs, ← missing, List.map_map]
    apply List.map_congr_left
    intro xs _
    simp only [Function.comp_apply, List.map_map]
    rfl

def readCells (r : Rank) (a : Readings) : Readings := fun s i => r ∘ a s i

private theorem apply_single (r : Rank) (a : Readings) (s i) :
    (single (a s i)).map r = single (readCells r a s i) := by
  simp [single, readCells]

private theorem apply_weave (r : Rank) (x y : Rank) :
    (weave x y).map r = weave (r ∘ x) (r ∘ y) := by
  rfl

private theorem apply_record (r : Rank) (a : Readings) (s i j) :
    (record a s i j).map r = record (readCells r a) s i j :=
  apply_weave r _ _

private theorem apply_singles (r : Rank) (a : Readings) (s i j) :
    (singles a s i j).map (List.map r) = singles (readCells r a) s i j := by
  simp only [singles, List.map_cons, List.map_nil, apply_single]

def ThreeGuards (Q : Test) (x y z : Rank) :=
  Pattern Q (jointTest 0 0) [weave x y,weave z y] [weave x z,weave z x] ∧
  Pattern Q (jointTest 0 1) [weave x y,weave y z] [weave x z,weave z x] ∧
  Pattern Q (jointTest 1 1) [weave y x,weave y z] [weave x z,weave z x]

def EndGuard (Q : Test) (f : Program) (a : Readings) (i : Nat) :=
  let x := f.src i
  let y := f.dst i
  if i%2 = 0 then
    Pattern Q (endTest true) (singles a f.K x y) [record a (f.K+1) y x]
  else Pattern Q (endTest false) (singles a 0 x y) [record a 0 x y]

/-- All named subgraphs, up to the indicated relabelling of pages. -/
structure Located (Q : Test) (f : Program) (a : Readings) : Prop where
  one : ∀ s i, s ≤ f.K+1 → i < f.p → Pattern Q uniqueTest [] [single (a s i)]
  triple : ∀ s i j k, 1 ≤ s → s ≤ f.K → i < f.p → j < f.p → k < f.p →
    i ≠ j → j ≠ k → i ≠ k → ThreeGuards Q (a s i) (a s j) (a s k)
  joined : ∀ i, i+1 < f.p → EndGuard Q f a i
  east : ∀ s i j, s < f.K → i < f.p → j < f.p → i ≠ j →
    Pattern Q (f.query s i j true) (singles a s i j ++ [record a s i j]) [record a (s+1) j i]
  west : ∀ s i j, 1 ≤ s → s ≤ f.K → i < f.p → j < f.p → i ≠ j →
    Pattern Q (f.query s i j false) (singles a s i j ++ [record a (s+1) j i]) [record a s i j]
  test : ∀ k i j, k < f.tests → i < f.p → j < f.p →
    f.tile k i = .x → f.tile k j = .y →
    Pattern Q comparisonTest
      [(record a (2*k+2) j i).drop 36, (record a (2*k+3) i j).take 6] []

variable {f : Program} {a : Readings}

theorem Located.atlas (x : Located Q f a) (h : Realizes Q r) :
    Atlas f (readCells r a) := by
  constructor
  · intro s i hi hp
    simpa only [List.map_nil,List.map_cons,apply_single] using (x.one s i hi hp).observe h
  · intro s i j k lo top hi hj hk d e g
    obtain ⟨p,q,v⟩ := x.triple s i j k lo top hi hj hk d e g
    unfold Triple readCells
    simpa only [List.map_cons,List.map_nil,apply_weave] using
      And.intro (p.observe h) (And.intro (q.observe h) (v.observe h))
  · intro i hi
    have u := x.joined i hi
    unfold EndGuard at u
    unfold Anchor
    dsimp only at u ⊢
    split at u
    · rw [if_pos (by assumption)]
      simpa only [List.map_cons, List.map_nil, apply_singles, apply_record] using u.observe h
    · rw [if_neg (by assumption)]
      simpa only [List.map_cons, List.map_nil, apply_singles, apply_record] using u.observe h
  · intro s i j hs hi hj d
    simpa only [List.map_cons,List.map_nil,List.map_append,apply_singles,apply_record] using
      (x.east s i j hs hi hj d).observe h
  · intro s i j hs hs' hi hj d
    simpa only [List.map_cons,List.map_nil,List.map_append,apply_singles,apply_record] using
      (x.west s i j hs hs' hi hj d).observe h
  · intro k i j hk hi hj tx ty
    exact (x.test k i j hk hi hj tx ty).observe h

end ThreeRows.Transmission
