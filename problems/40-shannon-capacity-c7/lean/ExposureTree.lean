import Depth

/-!
Sum over a finite tree of exposures. A node has a number of tickets
(an integer after a common scaling) and a list of final outcomes.
Every step gives its local ratio after clearing denominators.
The labels and order of the children may depend on the past.
-/
namespace C7.ExposureTree
open C7.Pool Seven.Template
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

structure Factor where
  up : Nat
  down : Nat

def top (steps : List Factor) := (steps.map Factor.up).prod
def bottom (steps : List Factor) := (steps.map Factor.down).prod

structure Packet (α : Type) where
  tickets : Nat
  outcomes : List α

variable {α : Type}

def charge (w : α → Nat) (xs : List α) := (xs.map w).sum

def issued (cs : List (Packet α)) := (cs.map Packet.tickets).sum
def ends (cs : List (Packet α)) := cs.flatMap Packet.outcomes

inductive Tree (w : α → Nat) (k : Nat) : List Factor → Packet α → Prop where
  | finish {x : α} {u : Nat} (ok : u ≤ k * w x) :
      Tree w k [] ⟨u,[x]⟩
  | next {f : Factor} {l : List Factor} {t : Nat} {cs : List (Packet α)}
      (pay : f.up * t ≤ f.down * issued cs)
      (later : ∀ c ∈ cs, Tree w k l c) :
      Tree w k (f::l) ⟨t, ends cs⟩

theorem add_children {w : α → Nat} {u v k : Nat} (cs : List (Packet α))
    (a : ∀ c ∈ cs, u * c.tickets ≤ v * (k * charge w c.outcomes)) :
    u * issued cs ≤ v * (k * charge w (ends cs)) := by
  induction cs with
  | nil => simp [issued, charge, ends]
  | cons c cs ih =>
    have h := a c (List.mem_cons_self ..)
    have t := ih (fun d hd => a _ (List.mem_cons_of_mem _ hd))
    have start : issued (c::cs) = c.tickets + issued cs := by simp [issued]
    have finish : charge w (ends (c::cs)) = charge w c.outcomes + charge w (ends cs) := by
      simp [ends,charge]
    rw [start,finish,Nat.mul_add,Nat.mul_add k,Nat.mul_add v]
    exact Nat.add_le_add h t

theorem accumulated {w : α → Nat} {k : Nat} {l : List Factor} {p : Packet α}
    (tree : Tree w k l p) :
    top l * p.tickets ≤ bottom l * (k * charge w p.outcomes) := by
  induction tree with
  | finish h => simpa [top,bottom,charge] using h
  | @next f l t cs h _ ih =>
    have combined := add_children cs ih
    change (f.up * top l) * t ≤ (f.down * bottom l) * (k * charge w (ends cs))
    calc
      _ = top l * (f.up * t) := by ac_rfl
      _ ≤ top l * (f.down * issued cs) := Nat.mul_le_mul_left _ h
      _ = f.down * (top l * issued cs) := by ac_rfl
      _ ≤ f.down * (bottom l * (k * charge w (ends cs))) := Nat.mul_le_mul_left _ combined
      _ = _ := by ac_rfl

theorem at_least (cs : List (Packet α)) (q : Nat) (h : ∀ c ∈ cs, q ≤ c.tickets) :
    cs.length * q ≤ issued cs := by
  induction cs with
  | nil => simp [issued]
  | cons c cs ih =>
    have t := ih (fun d hd => h _ (List.mem_cons_of_mem _ hd))
    have r := h c (List.mem_cons_self ..)
    rw [List.length_cons,Nat.succ_mul]
    change _ ≤ c.tickets + issued cs
    rw [Nat.add_comm _ q]
    exact Nat.add_le_add r t

/-- Expose just the permutations in one pool. The spare ranks
    can form any subset, as long as the profile is right. -/
theorem ranks {w : α → Nat} {k : Nat} {l : List Factor}
    (g : Groups) (labels : List Tag) (m : Nat)
    (h : profile labels (countP g) (countQ g) m)
    (cs : List (Packet α)) (q : Nat)
    (number : cs.length = accepted g labels)
    (each : ∀ c ∈ cs, q ≤ c.tickets)
    (later : ∀ c ∈ cs, Tree w k l c) :
    Tree w k (⟨options g,bin (countP g+countQ g) m * bin (countP g) (countQ g)⟩::l)
      ⟨all labels.length labels * q,ends cs⟩ := by
  refine Tree.next (cs:=cs) ?_ later
  change options g * (all labels.length labels * q) ≤
    (bin (countP g+countQ g) m * bin (countP g) (countQ g)) * issued cs
  have paid := at_least cs q each
  rw [number] at paid
  calc
    _ = (all labels.length labels * options g) * q := by ac_rfl
    _ = _ := congrArg (· * q) (matching g labels m h).symm
    _ = (bin (countP g+countQ g) m * bin (countP g) (countQ g)) *
        (accepted g labels * q) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ paid

theorem reorder {xs ys : List α} (w : α → Nat) (h : xs.Perm ys) :
    charge w xs = charge w ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (w a + ·) ih
  | swap a b _ => simp only [charge,List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jk => exact ih.trans jk

theorem subset {xs ys : List α} (w : α → Nat) (uniq : xs.Nodup)
    (incl : ∀ x ∈ xs, x ∈ ys) : charge w xs ≤ charge w ys := by
  classical
  induction xs generalizing ys with
  | nil => simp [charge]
  | cons a xs ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
    have ip : a ∈ ys := incl _ (List.mem_cons_self ..)
    rw [reorder w (List.perm_cons_erase ip)]
    apply Nat.add_le_add_left
    apply ih tail
    intro b hb
    have ne : b ≠ a := by
      intro eq
      apply fresh
      exact eq ▸ hb
    exact (List.mem_erase_of_ne ne).mpr (incl _ (List.mem_cons_of_mem _ hb))

theorem collect {w : α → Nat} {k t : Nat} {l : List Factor}
    {p : Packet α} {xs : List α} (tree : Tree w k l p)
    (pos : 0 < k) (start : k*t ≤ p.tickets)
    (distinct : p.outcomes.Nodup) (inside : ∀ x ∈ p.outcomes, x ∈ xs) :
    top l * t ≤ bottom l * charge w xs := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = top l * (k*t) := by ac_rfl
    _ ≤ top l * p.tickets := Nat.mul_le_mul_left _ start
    _ ≤ bottom l * (k * charge w p.outcomes) := accumulated tree
    _ ≤ bottom l * (k * charge w xs) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (subset w distinct inside))
    _ = _ := by ac_rfl

variable {Ω A : Type}

def events (plans : List Ω) (members : Ω → List A) : List (Ω × A) :=
  plans.flatMap (fun i => (members i).map (Prod.mk i))

def reward (a b : Nat) (w : Ω → Nat) (e : Ω → A → Row) (p : Ω × A) :=
  w p.1 * price a b (e p.1 p.2)

theorem one_schedule (a b : Nat) (w : Ω → Nat) (e : Ω → A → Row)
    (i : Ω) (xs : List A) :
    charge (reward a b w e) (xs.map (Prod.mk i)) =
      w i * score a b (xs.map (e i)) := by
  induction xs with
  | nil => simp [charge,score]
  | cons x xs ih =>
    change reward a b w e (i,x) + charge _ _ =
      w i * (price a b (e i x) + score a b (xs.map (e i)))
    rw [ih,Nat.mul_add]
    rfl

theorem schedules (a b : Nat) (w : Ω → Nat) (e : Ω → A → Row)
    (plans : List Ω) (members : Ω → List A) :
    charge (reward a b w e) (events plans members) =
      Across.weighted plans w (fun i => score a b ((members i).map (e i))) := by
  induction plans with
  | nil => simp [events,charge,Across.weighted]
  | cons i plans ih =>
    have first : charge (reward a b w e) (events (i::plans) members) =
        charge (reward a b w e) ((members i).map (Prod.mk i)) +
        charge (reward a b w e) (events plans members) := by
      simp only [events, List.flatMap_cons, charge, List.map_append, List.sum_append]
    rw [first,one_schedule,ih]
    rfl

#print axioms C7.ExposureTree.accumulated
#print axioms C7.ExposureTree.ranks
#print axioms C7.ExposureTree.collect
#print axioms C7.ExposureTree.schedules
end C7.ExposureTree
