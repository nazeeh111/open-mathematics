import Direct.ProbeSlots
import Mathlib.Data.Finset.Sum

/-! Local checks for the deterministic variant. Remove candidates
that fail many checks first. A small family of masks then handles the
rest. The same message must meet both families on the final test. -/

open Finset
open scoped Classical
noncomputable section

namespace Direct.Probe.Auxiliary

variable {C V J Y : Type} {u z e q : ℕ}
    [Fintype C] [Fintype V] [Nonempty V] [Fintype J] [Nonempty J]
    (ok : V → C → Prop) (symbol : J → C → Y) (mask : Finset (J × Y))

def fail (c : C) (x : V) := ¬ok x c

def wrong (c : C) := univ.filter (fail ok c)

def meets (T : Finset V) (S : Finset J) (c : C) :=
  (∀ x ∈ T, ok x c) ∧ Sieve.alive symbol mask S c

theorem screen (far : C → C → Prop)
    (sym : ∀ c d, far c d → far d c) (irr : ∀ c, ¬ far c c)
    (hu : 0 < u) (hz : 0 < z) (small : Fintype.card C < 2^e)
    (loss : ∀ v : Fin (q+1) → C, Sieve.separated far v →
      (∀ i, z*(wrong ok (v i)).card ≤ Fintype.card V) →
      Fintype.card J*(q+1)+u*mask.card ≤ u*(Sieve.used symbol v).card) :
    ∃ (T : Finset V) (S : Finset J) (D : Finset C),
      T.card ≤ z*e ∧ S.card ≤ u*e ∧ D.card ≤ q ∧
      ∀ c, meets ok symbol mask T S c → ∃ d ∈ D, ¬ far c d := by
  let bad := univ.filter fun c => Fintype.card V < z*(wrong ok c).card
  let missed := univ.filter fun c => (univ : Finset J).card ≤ u*(univ.filter (Sieve.failsAt symbol mask c)).card
  obtain ⟨T,_,left,discard⟩ := Sieve.hit_all (fail ok) bad univ univ_nonempty hz
    (fun c h => by rw [card_univ]; exact (mem_filter.mp h).2.le) ((card_le_univ bad).trans_lt small)
  obtain ⟨S,_,right,kill⟩ := Sieve.hit_all (Sieve.failsAt symbol mask) missed univ univ_nonempty hu
    (fun c h => (mem_filter.mp h).2) ((card_le_univ missed).trans_lt small)
  have no : ∀ v : Fin (q+1) → C, Sieve.separated far v →
      ¬∀ j, meets ok symbol mask T S (v j) := by
    intro v sep all
    have fair : ∀ i, z*(wrong ok (v i)).card ≤ Fintype.card V := by
      intro i
      by_contra! too
      obtain ⟨x,hx,fail⟩ := discard (v i) (mem_filter.mpr ⟨mem_univ _,too⟩)
      exact fail ((all i).1 _ hx)
    obtain ⟨i,h⟩ := Sieve.heavy symbol mask v (loss v sep fair)
    obtain ⟨j,hj,fail⟩ := kill (v i) (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact fail ((all i).2 _ hj)
  obtain ⟨D,few,_,near⟩ := Sieve.small_net _ far sym irr no
  exact ⟨T,S,D,left,right,few,near⟩

variable {M X I Fld W : Type} {h p l a f g : ℕ}
    [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]
    [Nonempty Fld] [DecidableEq W] [NeZero h]

/-- Left equalities are separate from the extra masks. An index
must meet both when a single joint test can be extended. -/
def both (verify : V → M → Prop) (letter : J → M → Y) (mask : Finset (J × Y)) :
    V ⊕ J → M → Prop :=
  Sum.elim verify (fun j m => (j,letter j m) ∈ mask)

theorem candidate_list (F : Fin h → Pencil X I p)
    (code : M → X → Fld) (tab : C → X → Fld)
    (column : Fin h → Fld → Fin h) (idx : M → C) (obey : W → M → Prop)
    (cert : X → Finset W)
    (verify : V → M → Prop) (letter : J → M → Y) (why : V ⊕ J → Finset W)
    (large : 4 ≤ p) (distance : ∀ i, distanceOnLines (F i) code)
    (small : Fintype.card C < 2^e) (hu : 0 < u) (hz : 0 < z)
    (size : ∀ x, (cert x).card ≤ l)
    (witness : ∀ m x, passes obey (cert x) m → code m x = tab (idx m) x)
    (short : ∀ j, (why j).card ≤ a)
    (check : ∀ m x, passes obey (why (.inl x)) m → verify x m → ok x (idx m))
    (read : ∀ m j, passes obey (why (.inr j)) m → symbol j (idx m) = letter j m)
    (loss : ∀ v : Fin (q+1) → C, Sieve.separated (far tab) v →
      (∀ i, z*(wrong ok (v i)).card ≤ Fintype.card V) →
      Fintype.card J*(q+1)+u*mask.card ≤ u*(Sieve.used symbol v).card)
    (room : g*a + q*((l+2*(e+e)*(p*l))+(l+2*(e+e)*(p*l))) ≤ f)
    (slots : z*e+u*e ≤ g) :
    ∃ L : Finset (Assignment h), L.card ≤ q ∧
      ∀ G, Extends G (columns F code column) obey (both verify letter mask) f g q →
        ∃ w ∈ L, Clique G w := by
  obtain ⟨T,S,D,left,right,few,near⟩ := screen ok symbol mask (far tab)
    (far_sym tab) (far_irr tab) hu hz small loss
  let R := T.disjSum S
  have limit : R.card ≤ g := by unfold R; rw [card_disjSum]; exact (Nat.add_le_add left right).trans slots
  let L := R.biUnion why
  have cost : L.card ≤ g*a := (card_biUnion_le_card_mul R why a (fun j _ => short j)).trans
    (Nat.mul_le_mul_right _ limit)
  choose evidence val paid force using fun c (i : Fin h) => round (F i) tab code large
    (distance i) small c idx obey cert size witness
  let answer := fun c i => column i (val c i)
  let close := fun m c => ¬ far tab (idx m) c
  refine ⟨D.image answer,card_image_le.trans few,?_⟩
  intro G extend
  have valid : ∀ m, passes obey L m → passes (both verify letter mask) R m →
      ∃ d ∈ D, close m d := by
    intro m hit seen
    have pay : ∀ j ∈ R, passes obey (why j) m :=
      fun j hj i hi => hit i (mem_biUnion.mpr ⟨j,hj,hi⟩)
    apply near
    constructor
    ·
      intro x hx
      have mem : Sum.inl x ∈ R := inl_mem_disjSum.mpr hx
      exact check m x (pay _ mem) (seen _ mem)
    intro j hj
    have mem : Sum.inr j ∈ R := inr_mem_disjSum.mpr hj
    rw [read m j (pay _ mem)]
    exact seen _ mem
  have holds : ∀ m c i, close m c → passes obey (evidence c i) m →
      columns F code column m i = answer c i := by
    intro m c i same pass
    exact congrArg (column i) (force c i m (lt_of_not_ge same) pass)
  obtain ⟨c,hc,found⟩ := one_test G _ _ _ extend L R D close answer evidence limit few paid
    ((Nat.add_le_add_right cost _).trans room) valid holds
  exact ⟨answer c,mem_image_of_mem _ hc,found⟩

end Direct.Probe.Auxiliary
