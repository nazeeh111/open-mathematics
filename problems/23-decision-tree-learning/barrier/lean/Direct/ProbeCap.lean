import Barrier.Cube

/-! A source graph is an input to the reduction. Only the target's
own bits are distributed uniformly in the learning problem. Here
we bound tree size simultaneously for every graph by combining the
trees of several graphs with known constant-column cliques. -/

open Finset UniformBarrier
open scoped Classical

namespace Direct.Probe

abbrev Vertex (h : ℕ) := Fin h × Fin h
abbrev Edge (h : ℕ) := Vertex h × Vertex h
abbrev Graph (h : ℕ) := Edge h → Bool
abbrev Assignment (h : ℕ) := Fin h → Fin h

variable {h q d s : ℕ} {I : Type}

def Clique (G : Graph h) (w : Assignment h) : Prop :=
  ∀ i j, i < j → G ((i,w i),(j,w j)) = true

def fill (G : Graph h) (c : Fin h) (e : Edge h) : Bool :=
  if e.1.2 = c ∧ e.2.2 = c ∧ e.1.1 < e.2.1 then true else G e

/-- No information about G is allowed before choosing the strategy
at a particular input x. -/
inductive Reader (h : ℕ) where
  | give : Bool → Reader h
  | ask : Edge h → (Bool → Reader h) → Reader h

namespace Reader

def run (G : Graph h) : Reader h → Bool
  | .give b => b
  | .ask i back => run G (back (G i))

def cost : Reader h → ℕ
  | .give _ => 0
  | .ask _ back => 1 + max (cost (back false)) (cost (back true))

def pins (G : Graph h) : Reader h → Finset (Edge h)
  | .give _ => ∅
  | .ask e back => insert e (pins G (back (G e)))

theorem cost_pins (G : Graph h) (p : Reader h) :
    (pins G p).card ≤ cost p := by
  induction p
  · simp [pins,cost]
  rename_i i back ih
  rw [pins,cost]
  refine (card_insert_le _ _).trans ?_
  specialize ih (G i)
  cases en : G i <;> rw [en] at ih <;> omega

theorem replay (G H : Graph h) (p : Reader h)
    (same : ∀ i ∈ pins G p, H i = G i) : run H p = run G p := by
  induction p
  · rfl
  rename_i i back ih
  rw [run,run,same i (mem_insert_self _ _)]
  exact ih _ (fun j hj => same _ (mem_insert_of_mem hj))

end Reader

/-- An answer may be fixed by the probes made on this very graph. -/
def Local (f : Graph h → Input I → Bool) (q : ℕ) : Prop :=
  ∀ (G : Graph h) (x : Input I), ∃ S : Finset (Edge h), S.card ≤ q ∧
    ∀ H : Graph h, (∀ i ∈ S, H i = G i) → f H x = f G x

theorem adaptive_local (p : Input I → Reader h) (bound : ∀ x, (p x).cost ≤ q) :
    Local (fun G x => (p x).run G) q := by
  intro G x
  exact ⟨(p x).pins G, ((p x).cost_pins G).trans (bound x), fun H => (p x).replay G H⟩

theorem filled (G : Graph h) (j : Fin h) :
    Clique (fill G j) (fun _ => j) := by
  intro u v huv
  simp [fill,huv]

theorem changes {f : Graph h → Input I → Bool} (locality : Local f q)
    (G : Graph h) (x : Input I) (J : Finset (Fin h)) :
    (J.filter fun c => f (fill G c) x ≠ f G x).card ≤ q := by
  obtain ⟨S,small,same⟩ := locality G x
  apply le_trans _ ((card_image_le (s := S) (f := fun e => e.1.2)).trans small)
  apply card_le_card
  intro c hc
  by_contra missed
  apply (mem_filter.mp hc).2
  apply same
  intro e he
  have ne : e.1.2 ≠ c := fun eq => missed (mem_image.mpr ⟨e,he,eq⟩)
  simp [fill,ne]

def height : UniformBarrier.Tree I → ℕ
  | .leaf _ => 0
  | .ask _ l r => max (height l) (height r) + 1

def Bounded (f : Input I → Bool) (d s : ℕ) :=
  ∃ t : UniformBarrier.Tree I, height t ≤ d ∧ t.leaves ≤ s ∧ t.run = f

def chain (next : Bool → UniformBarrier.Tree I) :
    UniformBarrier.Tree I → UniformBarrier.Tree I
  | .leaf b => next b
  | .ask i l r => .ask i (chain next l) (chain next r)

theorem chain_run (next : Bool → UniformBarrier.Tree I)
    (t : UniformBarrier.Tree I) (x : Input I) :
    (chain next t).run x = (next (t.run x)).run x := by
  induction t
  · rfl
  rename_i i l r hl hr
  cases b : x i <;> simp [chain,UniformBarrier.Tree.run,b,hl,hr]

theorem chain_cost (next : Bool → UniformBarrier.Tree I)
    (bound : ∀ b, height (next b) ≤ d ∧ (next b).leaves ≤ s)
    (t : UniformBarrier.Tree I) :
    height (chain next t) ≤ height t + d ∧ (chain next t).leaves ≤ t.leaves*s := by
  induction t
  · rename_i v; simpa [chain,height,UniformBarrier.Tree.leaves] using bound v
  rename_i i l r hl hr
  simp only [chain,height,UniformBarrier.Tree.leaves,add_mul]
  omega

theorem connect {f : Input I → Bool} {g : Bool → Input I → Bool} {b c : ℕ}
    (first : Bounded f d s) (next : ∀ y, Bounded (g y) b c) :
    Bounded (fun x => g (f x) x) (d+b) (s*c) := by
  obtain ⟨t,ht,lt,rfl⟩ := first
  unfold Bounded at next
  choose k cost size run using next
  obtain ⟨deep,few⟩ := chain_cost k (fun y => ⟨cost y,size y⟩) t
  refine ⟨_,deep.trans (Nat.add_le_add_right ht _),few.trans (Nat.mul_le_mul_right _ lt),?_⟩
  funext x
  rw [chain_run,run]

theorem evaluate {J : Type} [DecidableEq J] (A : Finset J)
    (f : J → Input I → Bool) (good : ∀ j ∈ A, Bounded (f j) d s)
    (final : Finset J → Bool) :
    Bounded (fun x => final (A.filter fun j => f j x = true)) (A.card*d) (s^A.card) := by
  induction A using Finset.induction_on generalizing final
  · exact ⟨.leaf (final ∅),by simp [height],by simp [UniformBarrier.Tree.leaves],by funext x; simp [UniformBarrier.Tree.run]⟩
  rename_i j A fresh ih
  rw [card_insert_of_not_mem fresh,Nat.succ_mul,add_comm,pow_succ,mul_comm (s^A.card)]
  let post := fun b : Bool => fun S : Finset J => final (if b then insert j S else S)
  have after : ∀ b, Bounded (fun x => post b (A.filter fun j => f j x = true)) (A.card*d) (s^A.card) := by
    intro b
    exact ih (fun a ha => good a (mem_insert_of_mem ha)) (post b)
  have ok := connect (good j (mem_insert_self _ _)) after
  simpa only [filter_insert,post] using ok

def YesCost (f : Graph h → Input I → Bool) (d s : ℕ) : Prop :=
  ∀ G, (∃ w, Clique G w) → Bounded (f G) d s

theorem compose {f : Graph h → Input I → Bool} (good : YesCost f d s)
    (G : Graph h) (J : Finset (Fin h)) (out : Finset (Fin h) → Bool) :
    Bounded (fun x => out (J.filter fun c => f (fill G c) x = true)) (J.card*d) (s^J.card) := by
  exact evaluate J (fun c => f (fill G c))
    (fun c _ => good _ ⟨_,filled G c⟩) out

theorem tally {J : Type} (A : Finset J) (read : J → Bool) (b : Bool)
    (size : A.card = 2*q+1) (few : (A.filter fun j => read j ≠ b).card ≤ q) :
    decide (q < (A.filter fun j => read j = true).card) = b := by
  have part := filter_card_add_filter_neg_card_eq_card (s := A) (fun j => read j = true)
  cases b
  · simp only [Bool.not_eq_false] at few; exact decide_eq_false (not_lt.mpr few)
  simp only [ne_eq] at few
  exact decide_eq_true (by omega)

/-- Arbitrary adaptive readers. A majority of the repaired graphs
even handles inputs at which the directions of change disagree. -/
theorem majority {f : Graph h → Input I → Bool} (locality : Local f q)
    (good : YesCost f d s) (enough : 2*q+1 ≤ h) (G : Graph h) :
    Bounded (f G) ((2*q+1)*d) (s^(2*q+1)) := by
  obtain ⟨J,_,size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin h))) (n := 2*q+1) (by simpa using enough)
  have cost := compose good G J (fun T => decide (q < T.card))
  rw [size] at cost
  have eq : (fun x => decide (q < (J.filter fun c => f (fill G c) x = true).card)) = f G :=
    funext fun x => tally J (fun c => f (fill G c) x) (f G x) size (changes locality G x J)
  exact eq ▸ cost

/-- The direction of the possible change is given by one public input
bit. After removing that bit the value can only drop under additions. -/
def Oriented (f : Graph h → Input I → Bool) (i : I) : Prop :=
  ∀ (G H : Graph h), (∀ e, G e = true → H e = true) →
    ∀ x, f G x = x i → f H x = x i

theorem unchanged {f : Graph h → Input I → Bool} (locality : Local f q)
    (G : Graph h) (x : Input I) {J : Finset (Fin h)} (size : J.card = q+1) :
    ∃ c ∈ J, f (fill G c) x = f G x := by
  by_contra! all
  have few := changes locality G x J
  rw [filter_eq_self.mpr all] at few
  omega

def vote (J : Finset (Fin h)) (z : Bool) (votes : Finset (Fin h)) : Bool :=
  if z then decide (votes = J) else decide votes.Nonempty

theorem vote_correct {f : Graph h → Input I → Bool} {i : I}
    (locality : Local f q) (orient : Oriented f i)
    (G : Graph h) (x : Input I) {J : Finset (Fin h)} (size : J.card = q+1) :
    vote J (x i) (J.filter fun c => f (fill G c) x = true) = f G x := by
  obtain ⟨c,hc,same⟩ := unchanged locality G x size
  have mono : f G x = x i → ∀ j, f (fill G j) x = x i := by
    intro he j
    exact orient G (fill G j) (fun e h => by simp [fill,h]) x he
  cases z : x i <;> cases val : f G x
  · have v := mono (val.trans z.symm); simp [vote,v,z]
  · exact decide_eq_true (show (J.filter fun j => f (fill G j) x = true).Nonempty from ⟨c,mem_filter.mpr ⟨hc,same.trans val⟩⟩)
  · have neg : (J.filter fun j => f (fill G j) x = true) ≠ J := by
      intro all
      have v := filter_eq_self.mp all c hc
      exact Bool.false_ne_true ((same.trans val).symm.trans v)
    exact decide_eq_false neg
  exact decide_eq_true (filter_eq_self.mpr (fun j _ => (mono (val.trans z.symm) j).trans z))

/-- For the signed monotone family, q+1 repaired graphs suffice
for an exact tree on each graph, including graphs with no solution. -/
theorem ceiling {f : Graph h → Input I → Bool} {i : I}
    (locality : Local f q) (orient : Oriented f i) (good : YesCost f d s)
    (enough : q+1 ≤ h) (G : Graph h) :
    Bounded (f G) (1+(q+1)*d) (2*s^(q+1)) := by
  obtain ⟨J,_,size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin h))) (n := q+1) (by simpa using enough)
  have read : Bounded (fun x : Input I => x i) 1 2 := by
    refine ⟨.ask i (.leaf false) (.leaf true),by simp [height],by simp [UniformBarrier.Tree.leaves],?_⟩
    funext x
    simp [UniformBarrier.Tree.run]
  let rest := fun z x => vote J z (J.filter fun c => f (fill G c) x = true)
  have good' : ∀ z, Bounded (rest z) ((q+1)*d) (s^(q+1)) := by
    intro z
    simpa only [size] using compose good G J (vote J z)
  have tree := connect read good'
  have eq : (fun x => rest (x i) x) = f G := funext fun x => vote_correct locality orient G x size
  exact eq ▸ tree

/-- A single set is specified even on inputs which do not match any
term. There the empty set is sufficient. -/
def target (i : I) (a : Input I → Bool) (S : Input I → Finset (Edge h))
    (G : Graph h) (x : Input I) : Bool :=
  (a x && decide (∀ e ∈ S x, G e = false)) != x i

variable (i : I) (a : Input I → Bool) (S : Input I → Finset (Edge h))

theorem target_local (cost : ∀ x, (S x).card ≤ q) :
    Local (target i a S) q := by
  intro G x
  refine ⟨S x,cost x,?_⟩
  intro H same
  have eq : (∀ e ∈ S x, H e = false) ↔ ∀ e ∈ S x, G e = false := forall_congr' (fun e => forall_congr' (fun he => by rw [same e he]))
  simp only [target,eq]

theorem target_oriented : Oriented (target i a S) i := by
  intro G H sub x hit
  have down : (∀ e ∈ S x, H e = false) → ∀ e ∈ S x, G e = false := fun truth e he => Bool.eq_false_iff.mpr (fun b => by simpa [truth e he] using sub e b)
  by_cases hh : ∀ e ∈ S x, H e = false
  · simpa only [target,decide_eq_true hh,decide_eq_true (down hh)] using hit
  simp only [target,decide_eq_false hh,Bool.and_false]
  cases x i <;> rfl

theorem target_ceiling (cost : ∀ x, (S x).card ≤ q)
    (good : YesCost (target i a S) d s) (enough : q+1 ≤ h) (G : Graph h) :
    Bounded (target i a S G) (1+(q+1)*d) (2*s^(q+1)) := by
  exact ceiling (target_local i a S cost) (target_oriented i a S) good enough G

end Direct.Probe
