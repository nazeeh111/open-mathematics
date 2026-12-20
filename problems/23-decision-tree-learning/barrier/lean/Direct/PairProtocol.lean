import Direct.PairDraw

/-! The oracle and the search decoder use a common random sample.
The list used for a given row set is independent of the predicate
family, the parity samples and both learner tapes. -/

open Finset Direct.Coding Direct.Parity UniformBarrier UniformBarrier.Validation
open scoped BigOperators Classical
noncomputable section
namespace Direct.Constraints.Plan

set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1400000

variable {s : Plan} {m c : ℕ} (E : Hom m s.N) (pred : Fin c → Word m → Prop)

abbrev symbols (d : s.Sample) := rows E d.1 d.2
abbrev Item (d : s.Sample) := Element (symbols (s := s) E d) pred s.z
abbrev MapLayout (d : s.Sample) :=
  Pointer.Layout s.R (Item (s := s) E pred d) s.p s.D s.b s.n

theorem row_count : Fintype.card s.R = s.TestSize := by
  simp only [R,Key,Tag,Row,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,TestSize,H,G]

theorem labels (b : s.Bounds c) (d : s.Sample) :
    2 * Fintype.card (Item (s := s) E pred d) ≤ 2^s.b := by
  apply LE.le.trans _ b.rare
  apply Nat.mul_le_mul_left
  simpa only [Fintype.card_fin,Fintype.card_sum,Tag,names,H,G] using
    Constraints.count (symbols (s := s) E d) pred s.z

theorem placement (b : s.Bounds c) (d : s.Sample) :
    Nonempty (MapLayout (s := s) E pred d) := by
  apply Pointer.has_layout
  · rw [row_count]; exact b.capacity
  · have := labels E pred b d
    omega
  rw [row_count]; exact b.space

structure Decoder where
  law : s.Ω → Finset s.R → Hom s.J m
  correct : ∀ d : s.Ω, first (s := s) d → ∀ M : Finset s.R, M.card ≤ s.N →
    Predicts E d M s.l s.t (law d M)

theorem prepare (b : s.Bounds c) (code : Shape E s.l) :
    Nonempty (Decoder (s := s) E) := by
  have step : ∀ (d : s.Ω) (M : Finset s.R), ∃ L : Hom s.J m,
      first (s := s) d → M.card ≤ s.N → Predicts E d M s.l s.t L := by
    intro d M
    by_cases ok : first (s := s) d ∧ M.card ≤ s.N
    · obtain ⟨L,top⟩ := predicted E d M code b.locality
        (primary_links E b d ok.1) (Nat.mul_div_le _ _) ok.2
      exact ⟨L,fun _ _ => top⟩
    exact ⟨0,fun u v => (ok ⟨u,v⟩).elim⟩
  choose law works using step
  exact ⟨law,fun d hd M few => works d M hd few⟩

abbrev Layouts := ∀ d : s.Sample, MapLayout (s := s) E pred d

variable {E pred} (π : Decoder (s := s) E) (place : Layouts (s := s) E pred)

def oracle (d : s.Sample) := Pointer.oracle (place d) (members (symbols (s := s) E d) pred s.z)

theorem balanced (d : s.Sample) :
    2*(univ.filter fun x => oracle place d x = true).card = 2^s.n :=
  Pointer.oracle_balanced _ _

theorem small_tree (b : s.Bounds c) (d : s.Sample) (sat : ∃ x, ∀ i, pred i x) :
    ∃ t : Answer s.n, t.leaves ≤ s.n ∧ ∀ x, t.run x = oracle place d x := by
  let row := symbols (s := s) E d
  apply Pointer.oracle_small (place d) (members row pred s.z)
    (frequency row pred) (W := s.W) _ (complete row pred s.z sat)
  · simpa only [k,G,Tag,Fintype.card_sum,Fintype.card_fin] using b.trees
  simpa only [H,Fintype.card_fin] using b.width

def choices (f : Finset s.R → Hom s.J m) (U : List (Finset s.R)) : List (Word m) :=
  U.flatMap fun M => (vectors s.J).map (f M)

theorem sizes (f : Finset s.R → Hom s.J m) (U : List (Finset s.R)) :
    (choices (s := s) f U).length = U.length * 2^s.J := by
  induction U
  · simp [choices]
  rename_i M tail ih
  simp only [choices,List.flatMap_cons,List.length_append,List.length_map,vectors_length,
    List.length_cons,Nat.succ_mul] at ih ⊢
  omega

def trials (d : s.Sample) (t : Answer s.n) :=
  choices (s := s) (π.law d.1) (Pointer.recover (place d) t)

def investigate (d : s.Sample) (t : Answer s.n) :=
  (trials π place d t).find? fun x => decide (∀ c, pred c x)

theorem trial_count (d : s.Sample) (t : Answer s.n) :
    (trials π place d t).length = t.leaves * 2^s.J := by
  rw [trials,sizes,Pointer.recover_count]

theorem verified (d : s.Sample) (t : Answer s.n) {x}
    (found : investigate π place d t = some x) : ∀ i, pred i x := by
  unfold investigate at found
  have good := List.find?_some found
  exact of_decide_eq_true good

theorem extract (b : s.Bounds c)
    {inputs : Fin c → Finset (Fin m)} (arity : Scope pred inputs s.a)
    (sat : ∃ x, ∀ i, pred i x)
    (d : s.Sample) (hd : valid (s := s) E d) (t : Answer s.n)
    (size : 4*t.leaves ≤ 2^s.N) (acc : s.n * errors (oracle place d) t ≤ 2^s.n) :
    (investigate π place d t).isSome = true := by
  let row := symbols (s := s) E d
  obtain ⟨_,_,hit⟩ := complete row pred s.z sat
  have live : ∀ e, (members row pred s.z e).Nonempty := by
    intro e
    obtain ⟨r,_,hr⟩ := hit e
    exact ⟨r,hr⟩
  obtain ⟨M,hm,cost,cover⟩ := Pointer.oracle_extract (place d) (members row pred s.z)
    (frequency row pred) (W := s.W) (by simpa only [Fintype.card_fin,H] using b.width)
    live (labels E pred b d) b.precision t size acc
  have limit : ListBound d.1.2 (s.u*s.len) s.T := by
    simpa only [Fintype.card_fin] using hd.1.2.2
  obtain ⟨y,satisfies⟩ := candidates E d.1 d.2 M (π.correct d.1 hd.1 M cost)
    hd.2 limit b.heavy b.paths.pb cost arity b.room b.fits cover
  apply List.find?_isSome.mpr
  exact ⟨π.law d.1 M y,List.mem_flatMap.mpr
    ⟨M,hm,List.mem_map.mpr ⟨y,vectors_all _ y,rfl⟩⟩,decide_eq_true satisfies⟩

end Direct.Constraints.Plan
