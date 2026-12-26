import RealizeMovie

/-! The oriented compass walk. Event indices go from zero to n;
actual columns are numbered 1 through n. The bit hit c is true for
an east or south vertex and false for a north or west vertex. -/
namespace Morgan.Comb
open Sweep Stack

structure Strip where
  n : Nat
  dir : Nat → Bool
  hit : Nat → Bool

def Strip.period (v : Strip) := v.n+v.n
def Strip.len (v : Strip) := v.period+1

def pulse (hit : Bool) : Int := if hit then -1 else 1

def localEvent (k : Nat) (p q h : Bool) : Event :=
  if p = q then
    if p then .change (pulse h) k (k+1) else .change (pulse h) (k+1) k
  else if h then .turn (!p) k (k+1) else .turn (!p) (k+1) k

def event (v : Strip) (k : Nat) : Event :=
  if k = 0 then .turn (v.dir 0) 1 1
  else if k = v.n then .turn (!v.dir (v.n-1)) v.n v.n
  else localEvent k (v.dir (k-1)) (v.dir k) (v.hit (k-1))

def script (v : Strip) := (List.range (v.n+1)).map (event v)

variable {v : Strip} {i j k : Nat}

theorem inScript (h : k ≤ v.n) : event v k ∈ script v :=
  List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩

theorem forLocal (h : i+1 < v.n) :
    localEvent (i+1) (v.dir i) (v.dir (i+1)) (v.hit i) ∈ script v := by
  have t := inScript (Nat.le_of_lt h)
  simpa [event, Nat.ne_of_lt h] using t

theorem positive (n : 0 < v.n) : ∀ a ∈ script v, a.positive := by
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  unfold event
  split
  · simp [Event.positive]
  split
  · simp [Event.positive,Nat.ne_of_gt n]
  unfold localEvent
  (repeat' split) <;> simp [Event.positive] <;> omega

theorem signed (v : Strip) : Signed (script v) := by
  intro d a b h
  obtain ⟨k,_,he⟩ := List.mem_map.mp h
  unfold event at he
  split at he
  · contradiction
  split at he
  · contradiction
  cases p : v.dir (k-1) <;> cases q : v.dir k <;> cases r : v.hit (k-1) <;>
    simp [localEvent,p,q,r,pulse] at he <;> unfold UnitStep <;> omega

def starts (v : Strip) (i k : Nat) : Int :=
  if 0 < i ∧ i ≤ v.n ∧ (if v.dir (i-1) then i-1 else i) = k then 1 else 0

private theorem inside_start (i k n : Nat) (d : Nat → Bool) (h : Bool) (lo : 0 < k) (hi : k < n) :
    weight i (localEvent k (d (k-1)) (d k) h) =
      if 0 < i ∧ i ≤ n ∧ (if d (i-1) then i-1 else i) = k then 1 else 0 := by
  by_cases e : i = k
  · subst i
    cases p : d (k-1) <;> cases q : d k <;> cases h <;>
      simp [weight,localEvent,p,q] <;> (repeat' split) <;> omega
  by_cases e' : i = k+1
  · subst i
    cases p : d (k-1) <;> cases q : d k <;> cases h <;>
      simp [weight,localEvent,p,q] <;> (repeat' split) <;> omega
  have no : (if d (i-1) then i-1 else i) ≠ k := by split <;> omega
  cases p : d (k-1) <;> cases q : d k <;> cases h <;>
    simp [weight,localEvent,p,q,e,e',no]

theorem at_start (n : 0 < v.n) (i k : Nat) (mx : k ≤ v.n) :
    weight i (event v k) = starts v i k := by
  by_cases h : k = 0
  · subst k
    by_cases e : i = 1
    · subst i
      cases o : v.dir 0 <;> simp [weight,event,starts,o,n,show 1 ≤ v.n by omega]
    have no : ¬ (0 < i ∧ i ≤ v.n ∧ (if v.dir (i-1) then i-1 else i) = 0) :=
      by intro h; split at h <;> omega
    simp [weight,event,starts,e,no]
  by_cases last : k = v.n
  · subst k
    by_cases e : i = v.n
    · subst i
      cases o : v.dir (v.n-1) <;> simp [weight,event,starts,o,h,n] <;> omega
    have no : ¬ (0 < i ∧ i ≤ v.n ∧ (if v.dir (i-1) then i-1 else i) = v.n) :=
      by intro h; split at h <;> omega
    simp [weight,event,starts,e,no,h]
  rw [event,if_neg h,if_neg last]
  exact inside_start _ _ _ _ _ (by omega) (by omega)

theorem total_range (f : Nat → Int) (n : Nat) :
    total f n = bill (List.range n) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_step,ih,List.range_succ,bill_append,bill_cons,bill_nil,Int.add_zero]

theorem unique_range (k n : Nat) :
    bill (List.range n) (fun i => if k = i then 1 else 0) = if k < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,bill_append,bill_cons,bill_nil,ih]
    (repeat' split) <;> omega

theorem one_owner (n : 0 < v.n) (i : Nat) :
    bill (script v) (weight i) = if 0 < i ∧ i ≤ v.n then 1 else 0 := by
  unfold script
  rw [bill_map,bill_congr (g := starts v i) (fun k h =>
    at_start n i k (Nat.le_of_lt_succ (List.mem_range.mp h)))]
  split
  next h =>
    let k := if v.dir (i-1) then i-1 else i
    have lt : k < v.n+1 := by unfold k; split <;> omega
    have e : starts v i = (fun j => if k = j then 1 else 0) := by
      funext j; simp only [starts,k,h.1,h.2,true_and]
    rw [e,unique_range,if_pos lt]
  next h =>
    apply bill_zero
    exact fun _ _ => if_neg (fun e => h ⟨e.1,e.2.1⟩)

theorem once (n : 0 < v.n) : Once (script v) := by
  intro i; rw [one_owner n]; split <;> omega

theorem present (h : 0 < i) (mx : i ≤ v.n) : born (script v) i := by
  rw [born_pos,one_owner (Nat.lt_of_lt_of_le h mx),if_pos ⟨h,mx⟩]; decide

end Morgan.Comb
