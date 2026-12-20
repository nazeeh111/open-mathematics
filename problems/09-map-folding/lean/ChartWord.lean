import ExplicitChart
import MorganUsage

/-! Compile arbitrary finite production lists to a word for the explicit
machine. The root is port zero. Other indices are shifted by one.
Children are stored by membership, so their order and repetitions in the
original lists do not change the existence of derivations. -/
namespace Morgan.Wire
open ThreeRows.Bounded ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau
open Uniform

variable {n : Nat}

def slot (r : List (Rule n)) (a : Nat) : Rule n :=
  r[a]?.getD ⟨false,[]⟩

theorem slot_iff (r : List (Rule n)) (a : Nat) (h : (slot r a).enabled = true) :
    a < r.length ∧ slot r a ∈ r := by
  by_cases e : a < r.length
  · exact ⟨e,by simp [slot,e]⟩
  · simp [slot,List.getElem?_eq_none (Nat.le_of_not_lt e)] at h

def family (g : Chart n) (roots : List (Rule n)) : Nat → List (Rule n)
  | 0 => roots
  | i+1 => if h : i < n then g ⟨i,h⟩ else []

def address (i a : Nat) := 2*packPair i a
def link (i a j : Nat) := 2*packPair (packPair i a) j + 1

def data (f : Nat → List (Rule n)) (i a : Nat) : List Nat :=
  if (slot (f i) a).enabled then
    address i a :: (slot (f i) a).children.map (fun j => link i a (j.val+1))
  else []

def bits (f : Nat → List (Rule n)) :=
  (List.range (n+1)).flatMap fun i =>
    (List.range (f i).length).flatMap fun a => data f i a

def extent (f : Nat → List (Rule n)) :=
  n+1 + (bits f).sum + ((List.range (n+1)).map (fun i => (f i).length)).sum

def encode (f : Nat → List (Rule n)) : Word :=
  Array.ofFn fun k : Fin (extent f) => decide (k.val ∈ bits f)

theorem length (f : Nat → List (Rule n)) : (encode f).size = extent f := by simp [encode]

theorem le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|m
    · omega
    · have := ih m
      omega

theorem read (f : Nat → List (Rule n)) (k : Nat) :
    (digit (encode f) k == 1) = true ↔ k ∈ bits f := by
  by_cases e : k < (encode f).size
  · rw [in_range e]
    simp [encode]
  · have out : k ∉ bits f := by
      intro m
      have := le_sum m
      rw [length] at e
      unfold extent at e
      omega
    simp [digit,Array.getElem?_eq_none (Nat.le_of_not_lt e),out]

theorem data_iff (f : Nat → List (Rule n)) (k : Nat) :
    k ∈ bits f ↔ ∃ i a, i ≤ n ∧ (slot (f i) a).enabled = true ∧
      (k = address i a ∨ ∃ j ∈ (slot (f i) a).children, k = link i a (j.val+1)) := by
  simp only [bits,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨i,hi,a,_,m⟩
    unfold data at m
    split at m
    · rename_i e
      refine ⟨i,a,by omega,e,?_⟩
      simpa [List.mem_map,eq_comm] using m
    · simp at m
  · rintro ⟨i,a,hi,e,m⟩
    refine ⟨i,by omega,a,(slot_iff _ _ e).1,?_⟩
    simpa [data,e,List.mem_map,eq_comm] using m

theorem enabled (f : Nat → List (Rule n)) (i a : Nat) :
    explicit.enable (encode f) i a = true ↔ i ≤ n ∧ (slot (f i) a).enabled = true := by
  change (digit _ (address i a) == 1) = true ↔ _
  rw [read,data_iff]
  constructor
  · rintro ⟨u,v,hu,hv,e|⟨j,_,e⟩⟩
    · unfold address at e
      obtain ⟨rfl,rfl⟩ := pair_unique.mp (show packPair i a = packPair u v by omega)
      exact ⟨hu,hv⟩
    · unfold link address at e
      omega
  · exact fun h => ⟨i,a,h.1,h.2,.inl rfl⟩

theorem child (f : Nat → List (Rule n)) (i a j : Nat) :
    explicit.uses (encode f) i a j = true ↔
      i ≤ n ∧ (slot (f i) a).enabled = true ∧
        ∃ k ∈ (slot (f i) a).children, j = k.val+1 := by
  change (digit _ (link i a j) == 1) = true ↔ _
  rw [read,data_iff]
  constructor
  · rintro ⟨u,v,hu,hv,e|⟨k,m,e⟩⟩
    · unfold link address at e
      omega
    · unfold link at e
      obtain ⟨p,q⟩ := pair_unique.mp (show packPair (packPair i a) j =
        packPair (packPair u v) (k.val+1) by omega)
      obtain ⟨rfl,rfl⟩ := pair_unique.mp p
      exact ⟨hu,hv,k,m,q⟩
  · rintro ⟨h,e,k,m,rfl⟩
    exact ⟨i,a,h,e,.inr ⟨k,m,rfl⟩⟩

end Morgan.Wire
