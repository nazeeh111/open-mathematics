import GraphRank
import ClippedOrder

/-! Connect visible-box sides and the quotient clipping budget. -/
namespace PalletLoading.ForcedCrossing
open Finset
variable {r q : Run} {row : Bool} {mark : Box → Prop}

def Span.restrict (s parent : Span) : Span :=
  ⟨max s.lo parent.lo, min s.hi parent.hi⟩

/-- The visible sides facing the hidden gap. The outer sides may be clipped. -/
def visibleBody (r : Run) (row : Bool) : Span :=
  ⟨(r.along row 0).hi,(r.along row r.last).lo⟩

def ClippedEnds (r : Run) (axis : Bool) (parent : Span) : Prop :=
  r.slot 0 = (r.along axis 0).restrict parent ∧
  r.slot r.last = (r.along axis r.last).restrict parent

theorem visible_body (h : Valid r row mark) {parent : Span}
    (hclip : ClippedEnds r row parent) : visibleBody r row = r.body := by
  have a := congrArg Span.lo hclip.1
  have b := congrArg Span.hi hclip.1
  have c := congrArg Span.lo hclip.2
  have d := congrArg Span.hi hclip.2
  simp only [Run.slot,Span.restrict,Nat.zero_add] at a b c d
  have lower : r.cut 0 < r.cut 1 := h.inc 0 (Nat.zero_le _)
  have middle := h.cut_lt h.size (by omega)
  have upper := h.inc r.last le_rfl
  have e : (r.along row 0).hi = r.cut 1 := by omega
  have f : (r.along row r.last).lo = r.cut r.last := by omega
  simp [visibleBody,Run.body,e,f]

def visibleTest (r q : Run) : Prop :=
  r.up ≠ q.up ∧ (r.facing true).meets (visibleBody q false) ∧
    (q.facing false).meets (visibleBody r true)

instance (r q : Run) : Decidable (visibleTest r q) := by unfold visibleTest; infer_instance

/-- A test in which only sides of the two adjacent retained entries
of each run occur. The order bit is determined by valid_of_triples. -/
theorem visible_decoder (hr : Valid r true mark) (hq : Valid q false mark)
    {a b : Span} (er : ClippedEnds r true a) (eq : ClippedEnds q false b)
    (parent : (r.facing true).meets q.body → (q.facing false).meets r.body →
      Compatible r q ∧ AtMostOne r q)
    (hb : Blocked r q) :
    visibleTest r q ↔ ∃! ij : ℕ × ℕ, Shared r q ij.1 ij.2 := by
  unfold visibleTest
  rw [visible_body hr er,visible_body hq eq]
  exact local_decoder hr hq parent hb

/-- The reader rejects duplicate preceding marks on a given axis.
An injective association to d marks bounds even the upper offset. -/
theorem edge_order_with_budget {U : Type} [Fintype U] [DecidableEq U]
    {qs : U → Run} {f : ℕ → U} (h : Family r qs f mark)
    {d i w : ℕ} (preceding : U → Fin d) (inj : Function.Injective preceding)
    (slots : UnitSlots r w) (hi : r.inner i) :
    r.cut i = r.body.lo + position r qs (f i)*w ∧
    r.cut (i+1) = r.body.lo + (position r qs (f i)+1)*w ∧
    position r qs (f i)+1 ≤ d := by
  obtain ⟨_,lower,rankBound⟩ := recover_from_neighbors h slots hi
  have count := Fintype.card_le_of_injective preceding inj
  rw [Fintype.card_fin] at count
  refine ⟨lower,?_,le_trans rankBound count⟩
  rw [slots i hi,lower,Nat.succ_mul,add_assoc]

#print axioms visible_body
#print axioms visible_decoder
#print axioms edge_order_with_budget
/-- Only two actual boxes are supplied. The middle entry is a dummy
never inspected by Candidate, neighbors or position. No validity of this
synthetic run is asserted. -/
def endpointsOnly (axis : Bool) (a b : Box) : Run :=
  let first := if axis then a.y else a.x
  let final := if axis then b.y else b.x
  let raised := if axis then decide (a.x.lo < b.x.lo) else decide (a.y.lo < b.y.lo)
  ⟨2, (fun i => if i = 1 then first.hi else final.lo),
    (fun i => if i = 0 then a else b), raised⟩

def screen (r : Run) (axis : Bool) : Run := endpointsOnly axis (r.box 0) (r.box r.last)

theorem screen_fields (h : Valid r row mark) {parent : Span}
    (ends : ClippedEnds r row parent) :
    (screen r row).up = r.up ∧ (screen r row).body = r.body ∧
    (screen r row).facing row = r.facing row := by
  have o := h.across_order (i:=0) (j:=r.last) (Nat.zero_le _) le_rfl
  have l := h.size
  have d : (screen r row).up = r.up := by
    cases ea : row <;> cases eb : r.up <;>
      simp [ea,eb,Run.across,screen,endpointsOnly] at o ⊢ <;> omega
  refine ⟨d,?_,?_⟩
  · rw [← visible_body h ends]
    cases row <;> rfl
  · unfold Run.facing
    rw [d]
    rfl

/-- Even the sign bit of each synthetic run is inferred from the two
visible lower coordinates. No hidden targets enter the decision. -/
theorem screen_decoder (hr : Valid r true mark) (hq : Valid q false mark)
    {a b : Span} (er : ClippedEnds r true a) (eq : ClippedEnds q false b)
    (parent : (r.facing true).meets q.body → (q.facing false).meets r.body →
      Compatible r q ∧ AtMostOne r q)
    (hb : Blocked r q) :
    Candidate (screen r true) (screen q false) ↔ ∃! ij : ℕ × ℕ, Shared r q ij.1 ij.2 := by
  obtain ⟨d,j,x⟩ := screen_fields hr er
  obtain ⟨e,i,y⟩ := screen_fields hq eq
  unfold Candidate
  rw [d,e,j,i,x,y]
  exact local_decoder hr hq parent hb

#print axioms screen_fields
#print axioms screen_decoder
end PalletLoading.ForcedCrossing
