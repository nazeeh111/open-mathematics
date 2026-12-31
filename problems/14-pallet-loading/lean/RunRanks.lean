import ForcedCrossing
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! Relate the local crossing criterion to the reader's rank and length tests. -/
namespace PalletLoading.ForcedCrossing
open Finset
variable {r q : Run} {axis : Bool} {mark : Box → Prop}

/-- The four physical quadrant contributions in the ordinary bit convention. -/
def covers (a b c d : ℤ) : ℤ := a*(1-c)+(1-a)*(1-d)+b*c+(1-b)*d

theorem covers_eq (a b c d : ℤ) :
    covers a b c d = 1 - (b-a)*(d-c) := by
  unfold covers
  ring

theorem covers_complement (a b c d : ℤ) :
    covers (1-a) (1-b) (1-c) (1-d) = covers a b c d := by
  rw [covers_eq,covers_eq]
  ring

def AtMostOne (r q : Run) : Prop :=
  ∀ i j, i < r.last → j < q.last →
    Four r i (q.cut (j+1)) (r.cut (i+1)) →
    covers (bit (r.across true i) (q.cut (j+1)))
      (bit (r.across true (i+1)) (q.cut (j+1)))
      (bit (q.across false j) (r.cut (i+1)))
      (bit (q.across false (j+1)) (r.cut (i+1))) ≤ 1

theorem safe_iff : Safe r q ↔ AtMostOne r q := by
  unfold Safe AtMostOne jump
  simp only [covers_eq,sub_le_self_iff]

/-- Only pairs with both open overlaps need a common parent cell. -/
theorem local_decoder (hr : Valid r true mark) (hq : Valid q false mark)
    (parent : (r.facing true).meets q.body → (q.facing false).meets r.body →
      Compatible r q ∧ AtMostOne r q)
    (hb : Blocked r q) :
    Candidate r q ↔ ∃! ij : ℕ × ℕ, Shared r q ij.1 ij.2 := by
  constructor
  · intro c
    obtain ⟨hc,hp⟩ := parent c.2.1 c.2.2
    exact (forced_unique_iff hr hq hc (safe_iff.mpr hp) hb).mp c
  · rintro ⟨⟨i,j⟩,h,_⟩
    exact shared_candidate hr hq hb h

/-- Nonzero consecutive triples force all adjacent comparisons to agree. -/
theorem consistent_steps (r : Run) (axis : Bool)
    (nonzero : ∀ i, r.inner i → r.triple axis i ≠ 0) {j : ℕ} (hj : j < r.last) :
    (r.across axis j).lo < (r.across axis (j+1)).lo ↔
      (r.across axis 0).lo < (r.across axis 1).lo := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have step := nonzero (j+1) ⟨by omega,hj⟩
    simp only [Run.triple,Nat.add_sub_cancel] at step
    have prev := ih (by omega)
    split_ifs at step <;> omega

/-- It suffices to know that projections are disjoint for neighbors and
that each internal triple is nonzero. The decoder orients by the two
retained endpoints. -/
theorem valid_of_triples (r : Run) (axis : Bool) (mark : Box → Prop)
    (size : 1 < r.last)
    (inc : ∀ i, i ≤ r.last → r.cut i < r.cut (i+1))
    (good : ∀ i, i ≤ r.last → (r.across axis i).good)
    (clipped : ∀ i, i ≤ r.last → (r.slot i).within (r.along axis i))
    (slots : ∀ i, r.inner i → r.slot i = r.along axis i)
    (retained : ∀ i, i ≤ r.last → (r.inner i ↔ ¬mark (r.box i)))
    (disjoint : ∀ i, i < r.last →
      (r.across axis i).hi ≤ (r.across axis (i+1)).lo ∨
      (r.across axis (i+1)).hi ≤ (r.across axis i).lo)
    (nonzero : ∀ i, r.inner i → r.triple axis i ≠ 0)
    (orientation : r.up = true ↔ (r.across axis 0).lo < (r.across axis r.last).lo) :
    Valid r axis mark := by
  let u : Bool := decide ((r.across axis 0).lo < (r.across axis 1).lo)
  let a := { r with up := u }
  have va : Valid a axis mark := by
    refine ⟨size,inc,good,clipped,slots,retained,?_⟩
    intro i hi
    have e := consistent_steps r axis nonzero hi
    have s := disjoint i hi
    have gi := good i (Nat.le_of_lt hi)
    have gj := good (i+1) hi
    unfold Span.good at gi gj
    change if u then (r.across axis i).hi ≤ (r.across axis (i+1)).lo
      else (r.across axis (i+1)).hi ≤ (r.across axis i).lo
    simp only [u,decide_eq_true_eq]
    split <;> omega
  have dir := va.across_order (i:=0) (j:=r.last) (Nat.zero_le _) le_rfl
  change (r.across axis 0).lo < (r.across axis r.last).lo ↔
    (u = true ∧ 0 < r.last) ∨ (u = false ∧ r.last < 0) at dir
  have hu : u = r.up := by
    cases eu : u <;> cases er : r.up <;> simp [eu,er] at dir orientation ⊢ <;> omega
  have ha : a = r := by simp [a,hu]
  exact ha ▸ va

/-- The disjoint partner run spans encountered at successive hidden slots.
The packing supplies these spans, and the slot cuts supply the target
projection strictly inside each span, possibly touching its sides. -/
structure Partners (r : Run) (axis : Bool) (p : ℕ → Span) : Prop where
  contains : ∀ i, r.inner i → (r.across axis i).within (p i)
  disjoint : ∀ i j, r.inner i → r.inner j → i ≠ j →
    (p i).hi ≤ (p j).lo ∨ (p j).hi ≤ (p i).lo

theorem row_contains (hr : Valid r true mark) (hq : Valid q false mark)
    {i j : ℕ} (pair : Shared r q i j) :
    (r.across true i).within q.body ∧ (q.across false j).within r.body := by
  have x : r.across true i = q.slot j := by
    rw [hq.exactSlot j pair.2.1]
    simp [Run.along,Run.across,pair.2.2]
  have y : q.across false j = r.slot i := by
    rw [hr.exactSlot i pair.1]
    simp [Run.along,Run.across,pair.2.2]
  rw [x,y]
  exact ⟨hq.slot_in_body pair.2.1,hr.slot_in_body pair.1⟩

def earlier (up : Bool) (a b : Span) := if up then a.lo < b.lo else b.lo < a.lo
instance (up : Bool) (a b : Span) : Decidable (earlier up a b) := by
  unfold earlier
  split <;> infer_instance

variable {p : ℕ → Span}

theorem partner_order (hr : Valid r axis mark) (hp : Partners r axis p)
    {i j : ℕ} (hi : r.inner i) (hj : r.inner j) :
    earlier r.up (p i) (p j) ↔ i < j := by
  by_cases eq : i = j
  · subst j
    simp [earlier]
  have gi := hr.good i (Nat.le_of_lt hi.2)
  have gj := hr.good j (Nat.le_of_lt hj.2)
  have ci := hp.contains i hi
  have cj := hp.contains j hj
  have sep := hp.disjoint i j hi hj eq
  have u := hr.across_order (Nat.le_of_lt hi.2) (Nat.le_of_lt hj.2)
  unfold Span.good at gi gj
  unfold Span.within at ci cj
  cases e : r.up <;> simp [earlier,e] at u ⊢ <;> omega

/-- Count earlier hidden neighbors after reversing a decreasing list. -/
def rank (r : Run) (p : ℕ → Span) (j : ℕ) :=
  ((Ico 1 r.last).filter fun i => earlier r.up (p i) (p j)).card

theorem rank_eq (hr : Valid r axis mark) (hp : Partners r axis p)
    {j : ℕ} (hj : r.inner j) : rank r p j = j-1 := by
  have eq : ((Ico 1 r.last).filter fun i => earlier r.up (p i) (p j)) = Ico 1 j := by
    ext i
    simp only [mem_filter,mem_Ico]
    by_cases hi : r.inner i
    · rw [partner_order hr hp hi hj]
      unfold Run.inner at hi hj
      omega
    unfold Run.inner at hi hj
    omega
  rw [rank,eq,Nat.card_Ico]

def UnitSlots (r : Run) (w : ℕ) : Prop :=
  ∀ i, r.inner i → r.cut (i+1) = r.cut i+w

theorem cut_at {w : ℕ} (h : UnitSlots r w) {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ r.last) :
    r.cut i = r.cut 1+(i-1)*w := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=0
    · subst i
      simp
    rw [h i ⟨by omega,hi⟩,ih (by omega) (by omega)]
    have g : (i+1-1)*w = (i-1)*w+w := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega

theorem reconstruct (hr : Valid r axis mark) (hp : Partners r axis p)
    {w : ℕ} (h : UnitSlots r w) {j : ℕ} (hj : r.inner j) :
    r.cut j = r.body.lo + rank r p j*w ∧
    r.body.hi - r.body.lo = (Ico 1 r.last).card*w := by
  rw [rank_eq hr hp hj,Nat.card_Ico]
  have one := cut_at h hj.1 (Nat.le_of_lt hj.2)
  have all := cut_at h (Nat.le_of_lt hr.size) le_rfl
  change r.cut j = r.cut 1 + (j-1)*w ∧ r.cut r.last-r.cut 1 = (r.last-1)*w
  omega

#print axioms covers_complement
#print axioms local_decoder
#print axioms valid_of_triples
#print axioms partner_order
#print axioms rank_eq
#print axioms reconstruct

end PalletLoading.ForcedCrossing
