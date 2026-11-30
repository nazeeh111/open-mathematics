import Std

/-!
Combinatorial splice for an arbitrary chain of consecutive rank blocks.
The interface consists of six bridges on one page, with increasing
outgoing and incoming port lists matched in reverse order.
-/

namespace MapFolding.ResetSplice

structure Edge where
  lo : Nat
  hi : Nat
  page : Nat

def Alternates (e f : Edge) : Prop :=
  (e.lo < f.lo ∧ f.lo < e.hi ∧ e.hi < f.hi) ∨
    (f.lo < e.lo ∧ e.lo < f.hi ∧ f.hi < e.hi)

def Contains (edge : Edge) (point : Nat) : Prop :=
  edge.lo < point ∧ point < edge.hi

def InBlock (cut : Nat → Nat) (block point : Nat) : Prop :=
  cut block ≤ point ∧ point < cut (block+1)

structure Chain (size : Nat) where
  cut : Nat → Nat
  orderedCuts : ∀ {i j}, i ≤ j → cut i ≤ cut j
  bridgePage : Nat
  incoming : Nat → Fin 6 → Nat
  outgoing : Nat → Fin 6 → Nat
  privateEdge : Nat → Edge → Prop
  incomingFits : ∀ {i}, 0 < i → i < size → ∀ k, InBlock cut i (incoming i k)
  outgoingFits : ∀ {i}, i+1 < size → ∀ k, InBlock cut i (outgoing i k)
  incomingIncreasing : ∀ {i k l}, 0 < i → i < size → k.val < l.val →
    incoming i k < incoming i l
  outgoingIncreasing : ∀ {i k l}, i+1 < size → k.val < l.val →
    outgoing i k < outgoing i l
  incomingBeforeOutgoing : ∀ {i}, 0 < i → i+1 < size → ∀ k l,
    incoming i k < outgoing i l
  privateFits : ∀ {i e}, privateEdge i e → InBlock cut i e.lo ∧ InBlock cut i e.hi
  privateDirected : ∀ {i e}, privateEdge i e → e.lo < e.hi
  privateNoncrossing : ∀ {i e f}, privateEdge i e → privateEdge i f → e.page = f.page →
    ¬ Alternates e f
  incomingExposed : ∀ {i e}, privateEdge i e → 0 < i → i < size →
    e.page = bridgePage → ∀ k, ¬ Contains e (incoming i k)
  outgoingExposed : ∀ {i e}, privateEdge i e → i+1 < size →
    e.page = bridgePage → ∀ k, ¬ Contains e (outgoing i k)

def Chain.bridge (s : Chain size) (i : Nat) (k : Fin 6) : Edge :=
  ⟨s.outgoing i k, s.incoming (i+1) k.rev, s.bridgePage⟩

inductive Spliced (s : Chain size) : Edge → Prop where
  | localEdge {i e} : i < size → s.privateEdge i e → Spliced s e
  | bridgeEdge {i k} : i+1 < size → Spliced s (s.bridge i k)

private theorem before_blocks (s : Chain size) {i j a b : Nat}
    (before : i < j) (first : InBlock s.cut i a) (second : InBlock s.cut j b) :
    a < b :=
  Nat.lt_of_lt_of_le first.2 (Nat.le_trans (s.orderedCuts before) second.1)

private theorem alternates_symm (e f : Edge) : Alternates e f ↔ Alternates f e := by
  simp only [Alternates, or_comm]

private theorem no_alternation_of_disjoint {e f : Edge} (separated : e.hi ≤ f.lo) :
    ¬ Alternates e f := by
  unfold Alternates
  omega

private theorem private_bridge (s : Chain size) {i j : Nat} {e : Edge} {k : Fin 6}
    (inside : s.privateEdge i e) (jFits : j+1 < size) (same : e.page = s.bridgePage) :
    ¬ Alternates e (s.bridge j k) := by
  obtain ⟨eLow, eHigh⟩ := s.privateFits inside
  have out := s.outgoingFits jFits k
  have into := s.incomingFits (i := j+1) (by omega) jFits k.rev
  by_cases atSource : i = j
  · subst i
    have highBelow := before_blocks s (show j < j+1 by omega) eHigh into
    have exposed := s.outgoingExposed inside jFits same k
    unfold Contains at exposed
    simp only [Alternates, Chain.bridge]
    omega
  by_cases atTarget : i = j+1
  · subst i
    have lowAbove := before_blocks s (show j < j+1 by omega) out eLow
    have exposed := s.incomingExposed inside (by omega) jFits same k.rev
    unfold Contains at exposed
    simp only [Alternates, Chain.bridge]
    omega
  by_cases before : i < j
  · exact no_alternation_of_disjoint (Nat.le_of_lt (before_blocks s before eHigh out))
  · have after : j+1 < i := by omega
    apply mt (alternates_symm e (s.bridge j k)).mp
    exact no_alternation_of_disjoint (Nat.le_of_lt (before_blocks s after into eLow))

private theorem bridges_same_source (s : Chain size) {i : Nat} (fits : i+1 < size)
    (k l : Fin 6) : ¬ Alternates (s.bridge i k) (s.bridge i l) := by
  rcases Nat.lt_trichotomy k.val l.val with less | eq | greater
  · have low := s.outgoingIncreasing fits less
    have rev : l.rev.val < k.rev.val := by
      rw [Fin.val_rev, Fin.val_rev]
      have lk := k.isLt
      have ll := l.isLt
      omega
    have high := s.incomingIncreasing (i := i+1) (by omega) fits rev
    simp only [Alternates, Chain.bridge]
    omega
  · have same : k = l := Fin.ext eq
    subst l
    simp only [Alternates, Chain.bridge]
    omega
  · have low := s.outgoingIncreasing fits greater
    have rev : k.rev.val < l.rev.val := by
      rw [Fin.val_rev, Fin.val_rev]
      have lk := k.isLt
      have ll := l.isLt
      omega
    have high := s.incomingIncreasing (i := i+1) (by omega) fits rev
    simp only [Alternates, Chain.bridge]
    omega

private theorem ordered_bridges (s : Chain size) {i j : Nat} {k l : Fin 6}
    (before : i < j) (iFits : i+1 < size) (jFits : j+1 < size) :
    (s.bridge i k).hi < (s.bridge j l).lo := by
  by_cases adjacent : i+1 = j
  · simp only [Chain.bridge, adjacent]
    exact s.incomingBeforeOutgoing (by omega) jFits k.rev l
  · have gap : i+1 < j := by omega
    exact before_blocks s gap (s.incomingFits (by omega) iFits k.rev) (s.outgoingFits jFits l)

private theorem bridges (s : Chain size) {i j : Nat} {k l : Fin 6}
    (iFits : i+1 < size) (jFits : j+1 < size) :
    ¬ Alternates (s.bridge i k) (s.bridge j l) := by
  rcases Nat.lt_trichotomy i j with before | equal | after
  · exact no_alternation_of_disjoint (Nat.le_of_lt (ordered_bridges s before iFits jFits))
  · subst j
    exact bridges_same_source s iFits k l
  · apply mt (alternates_symm _ _).mp
    exact no_alternation_of_disjoint (Nat.le_of_lt (ordered_bridges s after jFits iFits))

/-- Every resulting edge keeps its forward direction in the block order. -/
theorem splice_directed (s : Chain size) {e : Edge} (he : Spliced s e) : e.lo < e.hi := by
  cases he with
  | localEdge _ edge => exact s.privateDirected edge
  | @bridgeEdge i k hi =>
    exact before_blocks s (show i < i+1 by omega)
      (s.outgoingFits hi k) (s.incomingFits (by omega) hi k.rev)

/-- Every pair of resulting same-page edges is nonalternating, for any
chain length and any private edge sets with the stated local properties. -/
theorem splice_noncrossing (s : Chain size) {e f : Edge}
    (he : Spliced s e) (hf : Spliced s f) (same : e.page = f.page) :
    ¬ Alternates e f := by
  cases he with
  | @localEdge i e _ ep =>
    cases hf with
    | @localEdge j f _ fp =>
      rcases Nat.lt_trichotomy i j with before | equal | after
      · exact no_alternation_of_disjoint
          (Nat.le_of_lt (before_blocks s before (s.privateFits ep).2 (s.privateFits fp).1))
      · subst j
        exact s.privateNoncrossing ep fp same
      · apply mt (alternates_symm _ _).mp
        exact no_alternation_of_disjoint
          (Nat.le_of_lt (before_blocks s after (s.privateFits fp).2 (s.privateFits ep).1))
    | bridgeEdge jFits => exact private_bridge s ep jFits same
  | bridgeEdge iFits =>
    cases hf with
    | localEdge _ edge =>
      exact mt (alternates_symm _ _).mp (private_bridge s edge iFits same.symm)
    | bridgeEdge jFits => exact bridges s iFits jFits

/-- The three terminal seams pair consecutive ranks in a six-port list. -/
def terminalSeam (ports : Nat → Nat) (page : Nat) (i : Fin 3) : Edge :=
  ⟨ports (2*i.val), ports (2*i.val+1), page⟩

theorem terminalSeams_noncrossing (ports : Nat → Nat) (page : Nat)
    (increasing : ∀ {a b}, a < b → b < 6 → ports a < ports b)
    (i j : Fin 3) : ¬ Alternates (terminalSeam ports page i) (terminalSeam ports page j) := by
  have iBound := i.isLt
  have jBound := j.isLt
  rcases Nat.lt_trichotomy i.val j.val with before | equal | after
  · apply no_alternation_of_disjoint
    exact Nat.le_of_lt (increasing (show 2*i.val+1 < 2*j.val by omega) (by omega))
  · have same : i = j := Fin.ext equal
    subst j
    simp only [Alternates]
    omega
  · apply mt (alternates_symm _ _).mp
    apply no_alternation_of_disjoint
    exact Nat.le_of_lt (increasing (show 2*j.val+1 < 2*i.val by omega) (by omega))

theorem terminalSeam_avoids_incoming (ports : Nat → Nat) (page : Nat)
    (i : Fin 3) {incomingRank : Nat}
    (before : ∀ k, k < 6 → incomingRank < ports k) :
    ¬ Contains (terminalSeam ports page i) incomingRank := by
  have bound := i.isLt
  have early := before (2*i.val) (by omega)
  simp only [Contains, terminalSeam]
  omega

theorem terminalSeam_noncrossing_with_private (ports : Nat → Nat) (page : Nat)
    (i : Fin 3) (e : Edge) (exposed : ∀ k, k < 6 → ¬ Contains e (ports k)) :
    ¬ Alternates e (terminalSeam ports page i) := by
  have bound := i.isLt
  have openExposure := exposed (2*i.val) (by omega)
  have closeExposure := exposed (2*i.val+1) (by omega)
  simp only [Contains] at openExposure closeExposure
  simp only [Alternates, terminalSeam]
  omega

end MapFolding.ResetSplice
