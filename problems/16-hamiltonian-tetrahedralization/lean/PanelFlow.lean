import Std

/-! The directed cut argument and endpoint estimates. Values of x can
be order indices. The relation is the support of a nonnegative flow.
The two implications express that an edge strictly on one side cannot
stop in that direction before reaching the level. -/
namespace PanelFlow

variable {V : Type} (x : V → Nat) (s : Nat) (P : V → V → Prop)

def Crosses := ∃ u v, P u v ∧ x u ≤ s ∧ s < x v

theorem toRight (up : ∀ u v, P u v → x u < x v)
    (go : ∀ u v, P u v → x v ≤ s → ∃ w, P v w)
    (u v : V) (e : P u v) (h : x v ≤ s) :
    Crosses x s P := by
  obtain ⟨w, step⟩ := go u v e h
  by_cases right : x w ≤ s
  · have progress := up v w step
    exact toRight up go v w step right
  · exact ⟨v,w,step,h,Nat.lt_of_not_ge right⟩
termination_by s - x v
decreasing_by omega

theorem toLeft (up : ∀ u v, P u v → x u < x v)
    (go : ∀ u v, P u v → s < x u → ∃ w, P w u)
    (u v : V) (e : P u v) (h : s < x u) :
    Crosses x s P := by
  obtain ⟨w, step⟩ := go u v e h
  by_cases left : s < x w
  · have progress := up w u step
    exact toLeft up go w u step left
  · exact ⟨w,u,step,Nat.le_of_not_lt left,h⟩
termination_by x u
decreasing_by omega

theorem crosses (up : ∀ u v, P u v → x u < x v)
    (next : ∀ u v, P u v → x v ≤ s → ∃ w, P v w)
    (prev : ∀ u v, P u v → s < x u → ∃ w, P w u)
    (nonempty : ∃ u v, P u v) : Crosses x s P := by
  obtain ⟨u,v,h⟩ := nonempty
  by_cases r : x v ≤ s
  · exact toRight x s P up next u v h r
  by_cases l : s < x u
  · exact toLeft x s P up prev u v h l
  exact ⟨u,v,h,Nat.le_of_not_lt l,Nat.lt_of_not_ge r⟩

def changes : Nat → List Nat → Nat
  | _, [] => 0
  | i, j::r => (if i < j then 1 else 0) + changes j r

def Ordered : Nat → List Nat → Nat → Prop
  | i, [], k => i ≤ k
  | i, j::r, k => i ≤ j ∧ Ordered j r k

theorem cutBound {k : Nat} (r : List Nat) (i : Nat)
    (mono : Ordered i r k) : changes i r + i ≤ k := by
  induction r generalizing i with
  | nil => simpa [changes, Ordered] using mono
  | cons j r ih =>
    change i ≤ j ∧ Ordered j r k at mono
    have tail := ih j mono.2
    simp only [changes]
    split <;> omega

theorem flowStep (outgoing : List Nat) (positive : 0 < outgoing.sum) :
    ∃ u ∈ outgoing, 0 < u := by
  induction outgoing with
  | nil => simp at positive
  | cons a t ih =>
    by_cases pa : 0 < a
    · exact ⟨a, by simp, pa⟩
    rw [List.sum_cons] at positive
    obtain ⟨u, h, hu⟩ := ih (by omega)
    exact ⟨u, List.mem_cons_of_mem _ h, hu⟩

def lastRank : Nat → List Nat → Nat
  | i, [] => i
  | _, j::r => lastRank j r

/-- One entry (a list of ranks after the initial one) per disk. -/
def mixed : List (List Nat) → Nat → Nat
  | [], _ => 0
  | r::t, i => (if 0 < changes i r then 1 else 0) + mixed t (lastRank i r)

theorem concat (i : Nat) (r t : List Nat) :
    changes i (r ++ t) = changes i r + changes (lastRank i r) t := by
  induction r generalizing i with
  | nil => simp [changes, lastRank]
  | cons j r ih =>
    rw [List.cons_append, changes, ih j, changes, lastRank, Nat.add_assoc]

theorem mixedBound (R : List (List Nat)) (i : Nat) :
    mixed R i ≤ changes i R.flatten := by
  induction R generalizing i with
  | nil => simp [mixed, changes]
  | cons r t ih =>
    rw [mixed, List.flatten_cons, concat]
    have ht := ih (lastRank i r)
    split <;> omega

theorem atMost (R : List (List Nat)) {i k : Nat} (start : 0 < i)
    (mono : Ordered i R.flatten k) : mixed R i < k := by
  have h := mixedBound R i
  have g := cutBound R.flatten i mono
  omega

def intact : List Nat → Nat → Nat
  | [], _ => 0
  | m::r, L => L - m + intact r L

theorem cleanPanels (r : List Nat) (L k : Nat) (bound : ∀ m ∈ r, m < k) :
    r.length * (L + 1 - k) ≤ intact r L := by
  induction r with
  | nil => simp [intact]
  | cons m r ih =>
    have hm := bound m (by simp)
    have hr := ih (fun j h => bound j (by simp [h]))
    rw [intact, List.length_cons, Nat.succ_mul]
    omega

theorem endpointCount (J L k p : Nat) (r : List Nat)
    (clean : J - k ≤ r.length) (mixedPer : ∀ m ∈ r, m < k)
    (ends : intact r L ≤ 2*p) :
    (J - k) * (L + 1 - k) ≤ 2*p := by
  exact Nat.le_trans (Nat.mul_le_mul_right _ clean)
    (Nat.le_trans (cleanPanels r L k mixedPer) ends)

theorem fiveNeedThree (k : Nat) (few : k ≤ 5) :
    3 ≤ (6 - k) * (7 + 1 - k) := by
  have a : 1 ≤ 6 - k := by omega
  have b : 3 ≤ 7 + 1 - k := by omega
  exact Nat.mul_le_mul a b

theorem sparseBound (J k dirty varying p L good : Nat)
    (m : dirty ≤ k) (v : varying < k)
    (part : J ≤ dirty + varying + good)
    (ends : L * good ≤ 2*p) : L * (J + 1 - 2*k) ≤ 2*p :=
  Nat.le_trans (Nat.mul_le_mul_left L (show J + 1 - 2*k ≤ good by omega)) ends

theorem affineBound (J d split mixedCount p L good : Nat)
    (s : split < d) (m : mixedCount ≤ 5*(d-1))
    (part : J ≤ split + mixedCount + good) (ends : L * good ≤ 2*p) :
    L * (J - 6*(d-1)) ≤ 2*p :=
  Nat.le_trans (Nat.mul_le_mul_left L (show J - 6*(d-1) ≤ good by omega)) ends

#print axioms flowStep
#print axioms toRight
#print axioms toLeft
#print axioms crosses
#print axioms cutBound
#print axioms concat
#print axioms mixedBound
#print axioms atMost
#print axioms cleanPanels
#print axioms endpointCount
#print axioms fiveNeedThree
#print axioms sparseBound
#print axioms affineBound
end PanelFlow
