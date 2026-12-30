import Monotone.RuleSupport

/-!
A pin forces a whole named table. Two pins may impose incompatible
conditions even on the hidden address alone. This file proves the
separation using the *current* supports at the possible addresses.
-/
namespace CubeTree.Marker
open Finset Rule

variable {I : Type} [DecidableEq I]

def Forces (f g : Word I → Prop) (P K : Finset I) (x : Word I) :=
  ∀ y, Agree K y x → Matches f g P y

def Conflict (K L : Finset I) (x y : Word I) :=
  (K ∩ L).filter (fun i => x i ≠ y i)

variable {f g h : Word I → Prop} {J P Q K L U V : Finset I}
    {x y : Word I} {S : Word I → Finset I}

/-- Every setting compatible with the control part of this key
is capable of selecting a support containing the entire marker. -/
theorem permits
    (pureP : Disjoint J P) (active : ∀ i ∈ P, Live g i)
    (rule : ∀ z u v, Agree J u z → Agree J v z → Agree (S z) u v → (f u ↔ f v))
    (stable : ∀ z u, Agree J u z → S u = S z)
    (key : Forces f g P K x)
    (z : Word I) (ag : Agree (J ∩ K) z x) : P ⊆ S z := by
  have agreeK : Agree K (write J x z) x := by
    intro i hi
    by_cases hj : i ∈ J
    · simpa [write,hj] using ag i (mem_inter.mpr ⟨hj,hi⟩)
    simp [write,hj]
  have agreeJ : Agree J (write J x z) z := by
    intro i hi
    simp [write,hi]
  rw [← stable z _ agreeJ]
  exact Rule.subset S pureP active rule (key _ agreeK)

/-- Minimality forbids pins outside the union U of relevant data at
addresses allowing P, except for the address positions themselves. -/
theorem local_key
    (pureP : Disjoint J P) (active : ∀ i ∈ P, Live g i)
    (rule : ∀ z u v, Agree J u z → Agree J v z → Agree (S z) u v → (f u ↔ f v))
    (cloud : ∀ z, P ⊆ S z → S z ⊆ U)
    (key : Forces f g P K x)
    (minimal : ∀ i ∈ K, ¬ Forces f g P (K.erase i) x) :
    K ⊆ J ∪ U := by
  intro i hi
  by_contra far
  have offJ : i ∉ J := fun b => far (mem_union.mpr (.inl b))
  have offU : i ∉ U := fun b => far (mem_union.mpr (.inr b))
  apply minimal i hi
  intro y agree
  let v := write {i} y x
  have kv : Agree K v x := by
    intro j hj
    by_cases eq : j = i
    · simp [v,write,eq]
    simpa [v,write,eq] using agree j (mem_erase.mpr ⟨eq,hj⟩)
  have hit := key v kv
  have ins := cloud v (Rule.subset S pureP active rule hit)
  have still : Agree J y v := by
    intro j hj
    have ne : j ≠ i := fun eq => offJ (eq ▸ hj)
    simp [v,write,ne]
  intro z
  have read : Agree (S v) (write P y z) (write P v z) := by
    intro j hj
    have ne : j ≠ i := fun eq => offU (eq ▸ ins hj)
    simp [v,write,ne]
  have addr : Agree J (write P y z) v :=
    fun j hj => (outside pureP y z j hj).trans (still j hj)
  exact (rule v _ _ addr (outside pureP v z) read).trans (hit z)

/-- Separated pure markers have opposite control pins, even though
their full data witnesses may impose different values. -/
theorem opposing
    (pureP : Disjoint J P) (pureQ : Disjoint J Q)
    (liveP : ∀ i ∈ P, Live g i) (liveQ : ∀ i ∈ Q, Live h i)
    (rule : ∀ z u v, Agree J u z → Agree J v z → Agree (S z) u v → (f u ↔ f v))
    (stable : ∀ z u, Agree J u z → S u = S z)
    (keyP : Forces f g P K x) (keyQ : Forces f h Q L y)
    (separate : ∀ z, P ⊆ S z → Q ⊆ S z → False) :
    ∃ i ∈ Conflict K L x y, i ∈ J := by
  by_contra no
  let z := write K y x
  have okK : Agree (J ∩ K) z x := by
    intro i hi
    simp [z,write,(mem_inter.mp hi).2]
  have okL : Agree (J ∩ L) z y := by
    intro i hi
    obtain ⟨hj,hl⟩ := mem_inter.mp hi
    by_cases hk : i ∈ K
    · have eq : x i = y i := by
        by_contra ne
        exact no ⟨i,mem_filter.mpr ⟨mem_inter.mpr ⟨hk,hl⟩,ne⟩,hj⟩
      simp [z,write,hk,eq]
    simp [z,write,hk]
  exact separate z (permits pureP liveP rule stable keyP z okK)
    (permits pureQ liveQ rule stable keyQ z okL)

/-- Retain all opposing pins when there are at most a. For longer
lists retain any a+1. Taking fewer pins would invalidate the claim. -/
theorem keep {a : ℕ} {chosen : Finset I}
    (left : K ⊆ J ∪ U) (right : L ⊆ J ∪ V)
    (far : (U ∩ V).card ≤ a)
    (opposite : ∃ i ∈ Conflict K L x y, i ∈ J)
    (sub : chosen ⊆ Conflict K L x y)
    (num : chosen.card = min (a+1) (Conflict K L x y).card) :
    ∃ i ∈ chosen, i ∈ J := by
  by_cases short : (Conflict K L x y).card ≤ a+1
  · rw [eq_of_subset_of_card_le sub (by rw [num,min_eq_right short])]
    exact opposite
  by_contra miss
  have inBoth : chosen ⊆ U ∩ V := by
    intro i hi
    have off : i ∉ J := fun hj => miss ⟨i,hi,hj⟩
    have both := mem_inter.mp (mem_filter.mp (sub hi)).1
    exact mem_inter.mpr ⟨(mem_union.mp (left both.1)).resolve_left off,
      (mem_union.mp (right both.2)).resolve_left off⟩
  have atMost := (card_le_card inBoth).trans far
  rw [num,min_eq_left (le_of_not_ge short)] at atMost
  exact Nat.not_succ_le_self _ atMost

end CubeTree.Marker
