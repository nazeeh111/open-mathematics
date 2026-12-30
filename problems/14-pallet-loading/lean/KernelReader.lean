import KernelBound
import KernelComplete

/-! An arithmetic plan followed by a word over three symbols.
For normalized positive waste every real packing has an accepted
record. The size estimate here applies to the specified range of wall
periods. Acceptance is sound without any restriction on wall lengths. -/

namespace PalletLoading.Waste
open Lines

variable {P : Board} {K : ℕ} {p : Plan} {w : List Word.Letter}

instance (P : Board) (K : ℕ) : Decidable (P.Ok K) := by
  unfold Board.Ok
  infer_instance

def accept (P : Board) (K : ℕ) (p : Plan) (w : List Word.Letter) : Bool :=
  decide (0<K ∧ P.Ok K ∧ p.Valid P K) &&
    let Q := p.result P K
    if Q.Easy K then decide (w=[]) else Word.check Q.W Q.H Q.a Q.b Q.n K w

theorem accept_sound (h : accept P K p w=true) : P.Fits := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hk,ok,valid⟩,yes⟩ := h
  obtain ⟨next,_,_,_,same⟩ := p.spec hk ok valid
  apply same.mpr
  split at yes
  · rename_i easy
    exact Board.easy_fits next easy
  · exact Word.sound yes

private theorem make (hk : 0<K) (ok : P.Ok K) (f : P.Fits) :
    ∃ p w, accept P K p w=true ∧ (P.Range K → w.length≤budget K+K) := by
  obtain ⟨p,valid,fit⟩ := (plan_iff hk ok).mp f
  obtain ⟨next,size,_,_,_⟩ := p.spec hk ok valid
  by_cases quick : (p.result P K).Easy K
  · refine ⟨p,[],?_,by simp⟩
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq,if_pos quick]
    exact ⟨⟨hk,ok,valid⟩,trivial⟩
  have ha := next.2.2.1
  have hb := ha.trans_le next.2.2.2.1
  obtain ⟨w,len,yes⟩ := Word.complete ha hb next.2.2.2.2.2.2 fit
  refine ⟨p,w,?_,?_⟩
  · simp only [accept,Bool.and_eq_true,decide_eq_true_eq,if_neg quick]
    exact ⟨⟨hk,ok,valid⟩,yes⟩
  · intro range
    rw [len]
    exact Nat.add_le_add_right (Board.bound next size (p.range hk ok valid range) fit quick) _

theorem accept_iff (hk : 0<K) (ok : P.Ok K) :
    P.Fits ↔ ∃ p w, accept P K p w=true := by
  constructor
  · intro f
    obtain ⟨p,w,yes,_⟩ := make hk ok f
    exact ⟨p,w,yes⟩
  · exact fun ⟨_,_,h⟩ => accept_sound h

/-- Only signed axis labels need an offset. All eight numbers are
between zero and 2K on every accepting record. -/
def fields (p : Plan) (K : ℕ) : List ℤ :=
  [p.gap.l,p.gap.q,p.gap.h,p.gap.r,p.x.i+K,p.x.j+K,p.y.i+K,p.y.j+K]

theorem small_fields (h : accept P K p w=true) :
    (fields p K).length=8 ∧ ∀ i∈fields p K, 0≤i ∧ i≤2*(K:ℤ) := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨g,x,y,_⟩ := h.1.2.2
  unfold Gap.Valid at g
  unfold Axis.Small at x y
  refine ⟨rfl,?_⟩
  intro i hi
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

def wordBits : List Word.Letter → List Bool
  | [] => []
  | .tall::w => false::false::wordBits w
  | .wide::w => false::true::wordBits w
  | .hole::w => true::false::wordBits w

def parse : List Bool → Option (List Word.Letter)
  | [] => some []
  | false::false::v => (parse v).map (.tall :: ·)
  | false::true::v => (parse v).map (.wide :: ·)
  | true::false::v => (parse v).map (.hole :: ·)
  | _ => none

theorem bits (w) : parse (wordBits w)=some w ∧ (wordBits w).length=2*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons s w ih =>
    cases s <;> simp [wordBits,parse,ih.1,ih.2,Nat.mul_succ]

def read (P : Board) (K : ℕ) (p : Plan) (v : List Bool) : Bool :=
  match parse v with
  | none => false
  | some w => accept P K p w

theorem sound {v : List Bool} (ok : read P K p v=true) : P.Fits := by
  unfold read at ok
  split at ok
  · contradiction
  · exact accept_sound ok

/-- Eight arithmetic fields and a binary word. The cost is independent
of the original dimensions and count in this range. -/
theorem bounded_iff (hk : 0<K) (ok : P.Ok K) (range : P.Range K) :
    P.Fits ↔ ∃ p v, read P K p v=true ∧
      (fields p K).length=8 ∧ (∀ i∈fields p K, 0≤i ∧ i≤2*(K:ℤ)) ∧
      v.length≤2*(budget K+K) := by
  constructor
  · intro f
    obtain ⟨p,w,yes,len⟩ := make hk ok f
    obtain ⟨eight,small⟩ := small_fields yes
    refine ⟨p,wordBits w,?_,eight,small,?_⟩
    · rw [read,(bits w).1]
      exact yes
    · rw [(bits w).2]
      exact Nat.mul_le_mul_left _ (len range)
  · exact fun ⟨_,_,yes,_⟩ => sound yes

/-- Even a malformed input cannot cause the word phase to enumerate
a huge board after passing its length and area guards. -/
theorem word_area {W H a b n : ℕ} (ha : a≤6*K) (hb : b≤6*K)
    (area : W*H=n*(a*b)+K) (length : w.length=n+K) :
    W*H≤36*w.length^3+w.length := by
  have u : a≤6*w.length := by omega
  have v : b≤6*w.length := by omega
  calc
    _ = n*(a*b)+K := area
    _ ≤ w.length*(6*w.length*(6*w.length))+w.length :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.mul_le_mul u v)) (by omega)
    _ = _ := by ring

#print axioms accept_sound
#print axioms accept_iff
#print axioms small_fields
#print axioms bits
#print axioms sound
#print axioms bounded_iff
#print axioms word_area
end PalletLoading.Waste
