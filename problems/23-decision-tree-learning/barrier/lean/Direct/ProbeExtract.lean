import Direct.ProbeSlots
import Direct.ProbeMass

/-! Finite extraction from the test system. Each charge gives a list
indexed by a seed and local witnesses on light lines. Reindexing the
light lines is allowed to depend on the pins and their values. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Probe

variable {M C X I V W S Bn J Y B : Type} {h p l e u q f g a c K d : ℕ}
variable [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype C] [Nonempty V] [DecidableEq Bn] [DecidableEq W] [Nonempty W] [NeZero h]

structure Charge (M C X V W S Bn J Y : Type) where
  slots : W → Finset S
  bin : S → Bn
  line : W → S → M → Y
  sel : SlotsTest.Masks W S J Y
  tab : C → X → V
  idx : M → C
  cert : X → Finset W

namespace Charge

variable (r : Charge M C X V W S Bn J Y)
    (F : Fin h → Pencil X I p) (code : M → X → V)
    (column : Fin h → V → Fin h)
    (H : J → (X → V) → Y) (read : J → Finset X)

def Valid (code : M → X → V) (c l K d f : ℕ) : Prop :=
  SlotsTest.Enough r.slots r.bin d f ∧
  (∀ j, (r.sel.lines j).card ≤ c) ∧ r.sel.slots.card ≤ K ∧
  (∀ x, (r.cert x).card ≤ l) ∧
  ∀ m x, (∀ j ∈ r.cert x, SlotsTest.passesLine r.slots r.line r.sel d j m) → code m x = r.tab (r.idx m) x

def Covers (d f g q c : ℕ) (G : Graph h) :=
  SlotsTest.Covered r.slots r.bin r.line (fun j m => H j (code m))
    (columns F code column) r.sel G d f g q c

/-- Expansion ranges over the whole table alphabet. Sampling can be
checked before the charges and graphs are chosen. -/
def Expansion (H : J → (X → V) → Y) (q u K : ℕ) :=
  ∀ v : Fin (q+1) → (X → V), Sieve.separated (far (fun y => y)) v →
    Fintype.card J*(q+1)+u*K ≤ u*(Sieve.used H v).card

theorem recover (valid : r.Valid code c l K d f)
    (large : 4 ≤ p) (distance : ∀ i, distanceOnLines (F i) code)
    (small : Fintype.card C < 2^e)
    (locality : ∀ j Y Z, (∀ x ∈ read j, Y x = Z x) → H j Y = H j Z)
    (few : ∀ j, (read j).card ≤ a) (hu : 0 < u)
    (gap : Expansion H q u K)
    (room : u*e*(a*l) + q*((l+2*(e+e)*(p*l))+(l+2*(e+e)*(p*l))) ≤ f)
    (someLine : 0 < f) (slots : u*e ≤ g) :
    ∃ L : Finset (Assignment h), L.card ≤ q ∧
      ∀ G, r.Covers F code column H d f g q c G → ∃ w ∈ L, Clique G w := by
  obtain ⟨placement,light,cost,sizes,force⟩ := valid
  have bound : ∀ v : Fin (q+1) → C, Sieve.separated (far r.tab) v →
      Fintype.card J*(q+1)+u*r.sel.slots.card ≤ u*(Sieve.used (project r.tab H) v).card := by
    intro v farEnough
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left u cost) _) ?_
    exact gap (fun i => r.tab (v i)) farEnough
  obtain ⟨L,short,solves⟩ := common_list F code r.tab column r.idx
    (SlotsTest.passesLine r.slots r.line r.sel d) r.cert H read r.sel.slots
    large distance small locality few sizes force hu bound room slots
  refine ⟨L,short,?_⟩
  intro G cover
  exact solves G (SlotsTest.extension r.slots r.bin r.line _ _ _ G placement someLine light cover)

variable [Fintype B] [DecidableEq B]

def success (L : Finset B → Input B → Finset (Assignment h)) (G : Graph h)
    (K : ℕ) (t : UniformBarrier.Tree B) : Finset (Input B) :=
  univ.filter fun x => (t.tested x).card ≤ K ∧ ∃ w ∈ L (t.tested x) x, Clique G w

theorem extract_many (r : Finset B → Input B → Charge M C X V W S Bn J Y)
    (valid : ∀ S x, S.card ≤ K → (r S x).Valid code c l K d f)
    (large : 4 ≤ p) (distance : ∀ i, distanceOnLines (F i) code)
    (small : Fintype.card C < 2^e)
    (locality : ∀ j Y Z, (∀ x ∈ read j, Y x = Z x) → H j Y = H j Z)
    (few : ∀ j, (read j).card ≤ a) (hu : 0 < u)
    (gap : Expansion H q u K)
    (room : u*e*(a*l) + q*((l+2*(e+e)*(p*l))+(l+2*(e+e)*(p*l))) ≤ f)
    (someLine : 0 < f) (slots : u*e ≤ g) :
    ∃ L : Finset B → Input B → Finset (Assignment h),
      (∀ S x, (L S x).card ≤ q) ∧
      ∀ (G : Graph h) (target typ : Input B → Bool) (Z : ℕ),
      Editable target typ (fun S x => decide ((r S x).Covers F code column H d f g q c G)) K Z →
      ∀ t : UniformBarrier.Tree B,
      16 * (univ.filter fun x => typ x = false).card ≤ Fintype.card (Input B) →
      16 * (univ.filter fun x => (t.run x != target x) = true).card * 2^Z ≤
        Fintype.card (Input B) →
      16 * t.leaves ≤ 2^(K+1) →
      13 * Fintype.card (Input B) ≤ 16 * (success L G K t).card := by
  have chooseOne : ∀ S x, ∃ L : Finset (Assignment h), L.card ≤ q ∧
      (S.card ≤ K → ∀ G, (r S x).Covers F code column H d f g q c G →
       ∃ w ∈ L, Clique G w) := by
    intro S x
    by_cases ok : S.card ≤ K
    · obtain ⟨L,cap,good⟩ := recover (r S x) F code column H read (valid S x ok)
        large distance small locality few hu gap room someLine slots
      exact ⟨L,cap,fun _ => good⟩
    exact ⟨∅,by simp,fun bad => (ok bad).elim⟩
  choose L limit works using chooseOne
  refine ⟨L,limit,?_⟩
  intro G target typ Z change t typical accurate tiny
  refine (many_hits _ _ _ change t typical accurate tiny).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro x hx
  obtain ⟨_,bounded,ok⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,bounded,works _ x bounded G (of_decide_eq_true ok)⟩

end Charge
end Direct.Probe
