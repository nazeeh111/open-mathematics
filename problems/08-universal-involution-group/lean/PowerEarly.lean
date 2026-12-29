import PowerTrim

/-!
Earlier retirement in the collection modulo weights nine and ten.
A letter of weight at least six never occurs as a pivot. When it has
zero retained correction with every remaining pivot we can put it into
the abelian suffix. The invariant below compares the active letters
in order and remembers the XOR at every index, including retired ones.
-/

namespace UniversalInvolutionGroup.PC.Power.Batch.Early

def limit (i : Index) := max 60 (start (9 - table.weight i))

def active (i : Index) (u : Factor) : Bool := decide (u.1.val < limit i)

theorem retired (i : Index) (u : Factor) :
    active i u = false ↔ 60 ≤ u.1.val ∧ 9 ≤ table.weight i + table.weight u.1 := by
  simp only [active,decide_eq_false_iff_not,Nat.not_lt,limit,Nat.max_le]
  rw [table_cut u.1 (show 9 - table.weight i ≤ 20 by omega)]
  omega

def front (i : Index) (s : Factors) := s.filter (active i)

theorem front_later {i j : Index} (h : i ≤ j) (s : Factors) :
    front j (front i s) = front j s := by
  rw [front,front,List.filter_filter,front]
  congr 1
  funext u
  cases e : active i u
  · have p := (retired i u).mp e
    have w := table_mono h
    have d := (retired j u).mpr ⟨p.1,by omega⟩
    simp [e,d]
  · simp [e]

def tick (u : Factor) (k : Index) : Nat := if k = u.1 then u.2 else 0

theorem sum_cons (u : Factor) (s : Factors) (k : Index) :
    sumAt (u::s) k = tick u k ^^^ sumAt s k := by
  rw [sum_single,tick]
  split <;> simp

theorem sum_nil (k : Index) : sumAt [] k = 0 := Store.empty_get 9 _

theorem sum_append (s t : Factors) (k : Index) :
    sumAt (s ++ t) k = sumAt s k ^^^ sumAt t k := by
  induction s with
  | nil => simp only [List.nil_append,sum_nil,Nat.zero_xor]
  | cons a s ih => rw [List.cons_append,sum_cons,ih,sum_cons,Nat.xor_assoc]

def total (p : Parts) (k : Index) := sumAt p.live k ^^^ sumAt p.parked k

def send (i : Index) (u : Factor) (r : Parts) : Parts :=
  if limit i ≤ u.1.val then ⟨r.live,u::r.parked⟩ else ⟨u::r.live,r.parked⟩

def Rule (i : Index) (add : Factor → Parts → Parts) : Prop :=
  ∀ u p, (front i (add u p).live = front i [u] ++ front i p.live) ∧
    ∀ k, total (add u p) k = tick u k ^^^ total p k

private theorem put_live (i : Index) (u : Factor) (p : Parts) :
    front i (u::p.live) = front i [u] ++ front i p.live ∧
    ∀ k, total ⟨u::p.live,p.parked⟩ k = tick u k ^^^ total p k := by
  refine ⟨List.filter_append [u] p.live, fun k => ?_⟩
  simp only [total,sum_cons,Nat.xor_assoc]

private theorem put_away (i : Index) (u : Factor) (p : Parts) (h : active i u = false) :
    front i p.live = front i [u] ++ front i p.live ∧
    ∀ k, total ⟨p.live,u::p.parked⟩ k = tick u k ^^^ total p k := by
  refine ⟨by simp [front,h], fun k => ?_⟩
  simp only [total,sum_cons]
  ac_rfl

theorem send_rule (i : Index) : Rule i (send i) := by
  intro u p
  unfold send
  split
  next h => exact put_away i u p (by simp [active,Nat.not_lt.mpr h])
  next => exact put_live i u p

theorem original_rule (i : Index) (hi : i.val < 60) : Rule i (Parts.add i) := by
  intro u p
  unfold Parts.add
  split
  next h =>
    have e := cutoff_spec i hi (j := u.1) h
    exact put_away i u p ((retired i u).mpr ⟨e.1,by omega⟩)
  next => exact put_live i u p

theorem prepend_rule {i : Index} {add : Factor → Parts → Parts} (ok : Rule i add)
    (s : Factors) (p : Parts) :
    front i (s.foldr add p).live = front i s ++ front i p.live ∧
    ∀ k, total (s.foldr add p) k = sumAt s k ^^^ total p k := by
  induction s with
  | nil => simp [front,sum_nil]
  | cons u s ih =>
    rw [List.foldr_cons,(ok _ _).1,ih.1,← List.append_assoc]
    constructor
    · exact congrArg (· ++ front i p.live) ((List.filter_append [u] s).symm :
        front i [u] ++ front i s = front i ([u]++s))
    · intro k
      rw [(ok _ _).2,ih.2,sum_cons,Nat.xor_assoc]

def pass (i : Index) (add : Factor → Parts → Parts) : Factors → Step
  | [] => ⟨0,⟨[],[]⟩⟩
  | u::s =>
    let z := pass i add s
    if u.1 = i then ⟨u.2 ^^^ z.bits, z.rest⟩ else
    let r := reducedCorrection i u.1 (u.2 &&& z.bits)
    ⟨z.bits,add u (r.foldr add z.rest)⟩

theorem old_pass (i : Index) (s : Factors) :
    gatherShort i s = pass i (Parts.add i) s := by
  induction s with
  | nil => rfl
  | cons u s ih => rw [gatherShort,pass,ih]; rfl

structure View where
  bits : Nat
  live : Factors
  changeAt : Index → Nat

def observe (i : Index) (s : Factors) (z : Step) : View :=
  ⟨z.bits, front i z.rest.live, fun k => total z.rest k ^^^ sumAt s k⟩

def push (i : Index) (u : Factor) (v : View) : View :=
  if u.1 = i then
    ⟨u.2 ^^^ v.bits, v.live, fun k => tick u k ^^^ v.changeAt k⟩
  else
    let t := reducedCorrection i u.1 (u.2 &&& v.bits)
    ⟨v.bits,front i (u::t) ++ v.live,fun k => sumAt t k ^^^ v.changeAt k⟩

theorem erase (x y a b : Nat) :
    (x ^^^ (y ^^^ a)) ^^^ (x ^^^ b) = y ^^^ (a ^^^ b) := by
  rw [show (x ^^^ (y ^^^ a)) ^^^ (x ^^^ b) = (x ^^^ x) ^^^ (y ^^^ (a ^^^ b)) by ac_rfl,
    Nat.xor_self,Nat.zero_xor]

theorem obs_cons {add : Factor → Parts → Parts} {i : Index} (h : Rule i add)
    (u : Factor) (s : Factors) :
    observe i (u::s) (pass i add (u::s)) = push i u (observe i s (pass i add s)) := by
  rw [pass]
  by_cases e : u.1 = i
  · rw [if_pos e,push,if_pos e]
    simp only [observe,View.mk.injEq,true_and]
    funext k
    rw [sum_cons]
    ac_rfl
  · rw [if_neg e,push,if_neg e]
    let z := pass i add s
    let t := reducedCorrection i u.1 (u.2 &&& z.bits)
    let q := t.foldr add z.rest
    change observe i (u::s) ⟨z.bits,add u q⟩ =
      ⟨z.bits,front i (u::t) ++ front i z.rest.live,fun k =>
        sumAt t k ^^^ (total z.rest k ^^^ sumAt s k)⟩
    simp only [observe,View.mk.injEq,true_and]
    constructor
    · rw [(h u q).1,show front i q.live = _ from (prepend_rule h t z.rest).1,
        ← List.append_assoc]
      exact congrArg (· ++ front i z.rest.live) ((List.filter_append [u] t).symm :
        front i [u] ++ front i t = front i ([u]++t))
    · funext k
      rw [(h u q).2 k,show total q k = _ from (prepend_rule h t z.rest).2 k,
        sum_cons,erase]

theorem hidden {i : Index} (hi : i.val < 60) (u : Factor) (hu : active i u = false)
    (v : View) : push i u v = v := by
  obtain ⟨big,dead⟩ := (retired i u).mp hu
  have lt := Nat.lt_of_lt_of_le hi big
  have ne : u.1 ≠ i := fun e => (Nat.ne_of_lt lt) (congrArg Fin.val e.symm)
  cases v
  simp [push,ne,reducedCorrection,lt,dead,front,hu,sum_nil]

theorem obs_filter {i : Index} (hi : i.val < 60)
    {add add' : Factor → Parts → Parts} (ha : Rule i add) (hb : Rule i add')
    (s : Factors) :
    observe i s (pass i add s) =
      observe i (front i s) (pass i add' (front i s)) := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    rw [obs_cons ha,ih]
    cases h : active i u
    · rw [hidden hi u h,show front i (u::s) = front i s by simp [front,h]]
    · rw [show front i (u::s) = u::front i s by simp [front,h],obs_cons hb]

theorem obs_agree {i : Index} (hi : i.val < 60) (s t : Factors)
    (h : front i s = front i t) :
    observe i s (gatherShort i s) = observe i t (pass i (send i) t) := by
  rw [old_pass, obs_filter hi (original_rule i hi) (send_rule i) s,
      obs_filter hi (send_rule i) (send_rule i) t, h]

def sweep : List Index → Factors → Factors → Factors × Factors
  | [], xs, tail => ([], xs ++ tail)
  | i::ps, xs, tail =>
    let r := pass i (send i) xs
    let z := sweep ps r.rest.live (r.rest.parked ++ tail)
    ((i,r.bits)::z.1,z.2)

def result (s : Factors) :=
  let z := sweep pivots (trim s) []
  z.1 ++ normal (sumAt z.2) (lastIndices.filter keep)

theorem cancel (a b x y u v : Nat)
    (d : a ^^^ x = b ^^^ y) (t : x ^^^ u = y ^^^ v) : a ^^^ u = b ^^^ v := by
  have aux (m n w : Nat) : (m ^^^ n) ^^^ (n ^^^ w) = m ^^^ w := by
    rw [Nat.xor_assoc,← Nat.xor_assoc n n w,Nat.xor_self,Nat.zero_xor]
  rw [← aux a x u, d, t, aux]

theorem sweep_eq (ps : List Index) (order : ps.Pairwise (· < ·))
    (hp : ∀ i ∈ ps, i.val < 60) (s x t y : Factors)
    (hf : ∀ i ∈ ps, front i s = front i t)
    (ht : ∀ k, sumAt s k ^^^ sumAt x k = sumAt t k ^^^ sumAt y k) :
    (sweepShort ps s x).1 = (sweep ps t y).1 ∧
      sumAt (sweepShort ps s x).2 = sumAt (sweep ps t y).2 := by
  induction ps generalizing s x t y with
  | nil =>
    refine ⟨rfl,?_⟩
    funext k
    simp only [sweepShort,sweep,sum_append,ht]
  | cons i l ih =>
    obtain ⟨before,ord⟩ := List.pairwise_cons.mp order
    have e := obs_agree (hp i List.mem_cons_self) s t (hf i List.mem_cons_self)
    let r := gatherShort i s
    let z := pass i (send i) t
    have bits : r.bits = z.bits := congrArg View.bits e
    have live : front i r.rest.live = front i z.rest.live := congrArg View.live e
    have delta (k : Index) : total r.rest k ^^^ sumAt s k =
        total z.rest k ^^^ sumAt t k := congrFun (congrArg View.changeAt e) k
    have later (j : Index) (hj : j ∈ l) : front j r.rest.live = front j z.rest.live := by
      have le := Nat.le_of_lt (before j hj)
      rw [← front_later (i := i) (j := j) le,live,front_later le]
    have rem (k : Index) :
        sumAt r.rest.live k ^^^ sumAt (r.rest.parked ++ x) k =
        sumAt z.rest.live k ^^^ sumAt (z.rest.parked ++ y) k := by
      rw [sum_append,sum_append,← Nat.xor_assoc,← Nat.xor_assoc _ _ (sumAt y k)]
      exact cancel _ _ _ _ _ _ (delta k) (ht k)
    obtain ⟨eq,done⟩ := ih ord (fun j hj => hp j (List.mem_cons_of_mem _ hj))
      _ _ _ _ later rem
    unfold r z at bits eq done
    simp only [sweepShort,sweep,eq,done,bits,and_self]

theorem correct (s : Factors) : shortOrder s = result s := by
  have p := sweep_eq pivots ((fin_order 268).take)
    (fun i h => (mem_pivots i).mp h) (trim s) [] (trim s) []
    (fun _ _ => rfl) (fun _ => rfl)
  simp only [shortOrder,result,p.1,p.2]

#print axioms correct

end UniversalInvolutionGroup.PC.Power.Batch.Early
