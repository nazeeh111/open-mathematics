import Prophet58.AffinePricing
import Prophet58.Ledger

/-! A second parameter cover, now for coefficient 1/400. Each natural
number contains both computed total charges for a single rectangle and
the larger of the two lower endpoints used to set the price. The local
cost calculations themselves are separate from this checker. -/
namespace Prophet58.Margin

structure Box where
  id : ℕ
  l : ℕ
  u : ℕ
  m : ℕ
  t : ℕ
  first : ℕ
  second : ℕ
  lower : ℕ

def decode (n : ℕ) : Box :=
  ⟨n % 32768, (n >>> 15) % 262144, (n >>> 33) % 262144,
   (n >>> 51) % 8192, (n >>> 64) % 8192,
   (n >>> 77) % 4503599627370496, (n >>> 129) % 4503599627370496, n >>> 181⟩

def Box.total (x : Box) := max x.first x.second
def Box.units (x : Box) := (x.total * Affine.Grid.S + 70368744177663) / Ledger.S
def Box.price (x : Box) : Ledger.Row := ⟨x.id,x.l,x.u,x.lower,0,0⟩

def Box.test (x : Box) :=
  decide (5 ≤ x.l) && decide (13 ≤ x.m) &&
  decide (x.total * Affine.Grid.S ≤ x.units * Ledger.S) &&
  Affine.Grid.margin x.l x.m x.units && Ledger.corner x.price x.m

structure Strip where
  start : ℕ
  finish : ℕ
  boxes : List ℕ

def row (m t last : ℕ) : ℕ → List ℕ → Bool
  | first, [] => decide (last < first)
  | first, n::ns =>
    let r := decode n
    decide (r.m ≤ m) && decide (t ≤ r.t) && decide (r.l ≤ first) &&
      r.test && row m t last (r.u+1) ns

def cover (first : ℕ) (last : ℕ → ℕ) (endM : ℕ) : ℕ → List Strip → Bool
  | atM, [] => decide (endM < atM)
  | atM, s::ss =>
    decide (s.start ≤ atM) && row s.start s.finish (last s.finish) first s.boxes &&
      cover first last endM (s.finish+1) ss

def InBox (k M : ℕ) (x : Box) :=
  x.l ≤ k ∧ k ≤ x.u ∧ x.m ≤ M ∧ M ≤ x.t

def Hit (items : List Strip) (k M : ℕ) (x : Box) : Prop :=
  ∃ s ∈ items, ∃ n ∈ s.boxes, decode n = x ∧ InBox k M x

theorem row_sound {m t k M a b : ℕ} {xs : List ℕ}
    (h : row m t b a xs = true) (ha : a ≤ k) (hb : k ≤ b)
    (hm : m ≤ M) (ht : M ≤ t) :
    ∃ n ∈ xs, InBox k M (decode n) ∧ (decode n).test = true := by
  induction xs generalizing a with
  | nil =>
    simp only [row,decide_eq_true_eq] at h
    omega
  | cons n ns ih =>
    simp only [row,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨l,u⟩,s⟩,f⟩,g⟩ := h
    by_cases v : k ≤ (decode n).u
    · exact ⟨n,List.mem_cons_self,⟨Nat.le_trans s ha,v,Nat.le_trans l hm,Nat.le_trans ht u⟩,f⟩
    obtain ⟨i,hi,e⟩ := ih g (show (decode n).u+1 ≤ k by omega)
    exact ⟨i,List.mem_cons_of_mem n hi,e⟩

theorem cover_sound {first endM start k M : ℕ} {last : ℕ → ℕ} {xs : List Strip}
    (h : cover first last endM start xs = true) (hk : first ≤ k)
    (hr : ∀ t, M ≤ t → k ≤ last t) (ha : start ≤ M) (hb : M ≤ endM) :
    ∃ x, Hit xs k M x ∧ x.test = true := by
  induction xs generalizing start with
  | nil =>
    simp only [cover,decide_eq_true_eq] at h
    omega
  | cons s ss ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨l,q⟩,u⟩ := h
    by_cases e : M ≤ s.finish
    · obtain ⟨n,hn,w,f⟩ := row_sound q hk (hr _ e) (Nat.le_trans l ha) e
      exact ⟨_,⟨s,List.mem_cons_self,n,hn,rfl,w⟩,f⟩
    obtain ⟨x,⟨v,hv,n,hn,he,b⟩,f⟩ := ih u (show s.finish+1 ≤ M by omega)
    exact ⟨x,⟨v,List.mem_cons_of_mem s hv,n,hn,he,b⟩,f⟩

end Prophet58.Margin
