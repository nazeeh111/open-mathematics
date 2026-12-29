import PowerSweep

/-!
Collecting the abelian suffix by XOR. A binary tree of depth nine
stores the accumulated column at each index. Only the path to the
updated leaf is visited.
-/

namespace UniversalInvolutionGroup.PC.Power.Batch

inductive Store where
  | empty
  | endval (x : Nat)
  | branch (l r : Store)

namespace Store

def left : Store → Store
  | branch l _ => l
  | _ => empty

def right : Store → Store
  | branch _ r => r
  | _ => empty

def amount : Store → Nat
  | endval x => x
  | _ => 0

def get : Nat → Nat → Store → Nat
  | 0, _, t => amount t
  | n+1, i, t =>
    if i < 2^n then get n i t.left else get n (i-2^n) t.right

def add : Nat → Nat → Nat → Store → Store
  | 0, _, a, t => endval (a ^^^ amount t)
  | n+1, i, a, t =>
    if i < 2^n then branch (add n i a t.left) t.right
    else branch t.left (add n (i-2^n) a t.right)

theorem empty_get (n i : Nat) : get n i empty = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [get]
    split <;> apply ih

theorem get_add (n i j a : Nat) (t : Store) (hi : i < 2^n) (hj : j < 2^n) :
    get n j (add n i a t) = if j = i then a ^^^ get n j t else get n j t := by
  induction n generalizing i j t with
  | zero =>
    have e : j = i := by simp only [Nat.pow_zero] at hi hj; omega
    rw [if_pos e]
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at hi hj
    by_cases li : i < 2^n
    · by_cases lj : j < 2^n
      · simp only [add, get, if_pos li, if_pos lj, left]
        exact ih _ _ _ li lj
      · simp only [add, get, if_pos li, if_neg lj, right,
          if_neg (by omega : j ≠ i)]
    · by_cases lj : j < 2^n
      · simp only [add, get, if_neg li, if_pos lj, left,
          if_neg (by omega : j ≠ i)]
      · simp only [add, get, if_neg li, if_neg lj, right]
        rw [ih _ _ _ (by omega) (by omega)]
        have he : (j - 2^n = i - 2^n) ↔ j = i := by omega
        simp only [he]

end Store

def pack : Factors → Store
  | [] => .empty
  | u :: s => Store.add 9 u.1.val u.2 (pack s)

def sumAt (s : Factors) (i : Index) : Nat := Store.get 9 i.val (pack s)

theorem sum_single (u : Factor) (s : Factors) (i : Index) :
    sumAt (u :: s) i = if i = u.1 then u.2 ^^^ sumAt s i else sumAt s i := by
  have h (j : Index) : j.val < 2^9 := Nat.lt_trans j.isLt (by decide)
  simp only [sumAt, pack, Store.get_add _ _ _ _ _ (h u.1) (h i), Fin.val_inj]

variable {A : Type} (C : Coordinates table A) (k : Nat)
local infixr:70 " * " => C.G.mul

theorem add_to_normal (u : Factor) (hu : 60 ≤ u.1.val)
    (p : Index → Nat) (l : List Index) (nd : l.Nodup)
    (large : ∀ j ∈ l, 60 ≤ j.val) (mem : u.1 ∈ l) :
    gen C k u * value C k (normal p l) =
      value C k (normal (fun i => if i = u.1 then u.2 ^^^ p i else p i) l) := by
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp nd
    let q := fun i => if i = u.1 then u.2 ^^^ p i else p i
    change gen C k u * (gen C k (j,p j) * value C k (normal p l)) =
      gen C k (j, q j) * value C k (normal q l)
    rcases List.mem_cons.mp mem with e | m
    · have he : normal q l = normal p l := by
        apply List.map_congr_left
        intro i hi
        have h : i ≠ u.1 := fun x => hne (x.trans e ▸ hi)
        simp [q, h]
      subst j
      rw [he, ← C.G.assoc]
      simp only [gen, q, if_true, Nat.testBit_xor, addGen]
    · have h : j ≠ u.1 := by intro e; subst j; contradiction
      have eq : q j = p j := if_neg h
      have cg : C.G.Commutes (gen C k u) (gen C k (j,p j)) := by
        apply gen_commutes
        have w1 := high_min hu
        have w2 := high_min (large j List.mem_cons_self)
        change 10 < table.weight u.1 + table.weight j
        omega
      rw [eq, ← C.G.assoc, cg, C.G.assoc,
        ih nd (fun i hi => large i (List.mem_cons_of_mem _ hi)) m]

theorem high_pack (s : Factors) (hs : highOnly s) :
    value C k s = value C k (normal (sumAt s) lastIndices) := by
  induction s with
  | nil =>
    rw [value_normal]
    have e : lastIndices.filter (fun i => (sumAt [] i).testBit k) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j _
      simp [sumAt, pack, Store.empty_get]
    rw [e]
    rfl
  | cons u s ih =>
    have h := hs u List.mem_cons_self
    have e : sumAt (u :: s) = fun i => if i = u.1 then u.2 ^^^ sumAt s i else sumAt s i :=
      funext (sum_single u s)
    rw [value, ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)), e]
    exact add_to_normal C k u h _ _ nd_letters.drop
      (fun _ hj => in_suffix.mp hj) (in_suffix.mpr h)

def ordered (s : Factors) :=
  let z := collectBatch s
  z.1 ++ normal (sumAt z.2) lastIndices

theorem ordered_sound (s : Factors) :
    (ordered s).map Prod.fst = letters ∧ value C k (ordered s) = value C k s := by
  obtain ⟨indices,high,eq⟩ := collection C k s
  constructor
  · simp only [ordered, List.map_append, indices, normal, List.map_map, Function.comp_def,
      pivots, lastIndices]
    change letters.take 60 ++ (letters.drop 60).map id = letters
    rw [List.map_id, List.take_append_drop]
  · rw [ordered, value_append, ← high_pack C k _ high]
    exact eq.symm

#print axioms ordered_sound

end UniversalInvolutionGroup.PC.Power.Batch
