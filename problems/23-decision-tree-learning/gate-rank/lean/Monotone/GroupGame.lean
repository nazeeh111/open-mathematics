import Monotone.PriceScan

/-! Contract one group of equal columns. The comparator chooses its
own order. A single lift of each new path works for every price vector,
so it preserves both the budget and the fee bound simultaneously. -/
namespace CubeTree.GroupGame
open Tree Finset
variable {I : Type} [DecidableEq I]

def bill {J : Type} (w : J → ℕ) (x : J → Bool) : Tree J → ℕ
  | .leaf _ => 0
  | .ask i l r => w i + if x i then bill w x r else bill w x l

def pass : Tree I → Tree (Option I)
  | .leaf v => .leaf v
  | .ask i l r => .ask (some i) (pass l) (pass r)

def merge (S : Finset I) : Tree I → Tree (Option I)
  | .leaf v => .leaf v
  | .ask i l r =>
    if i ∈ S then
      if S.erase i = ∅ then .ask none (pass l) (pass r)
      else merge (S.erase i) r
    else .ask (some i) (merge S l) (merge S r)

def price (G : Finset I) (w : I → ℕ) : Option I → ℕ
  | none => ∑ i ∈ G, w i
  | some i => w i

def fill (G : Finset I) (j : I) (x : Option I → Bool) (i : I) :=
  if i = j then x none else if i ∈ G then true else x (some i)

theorem conjunction (G : Finset I) (j : I) (m : j ∈ G) (x : Option I → Bool) :
    (∀ i ∈ G, fill G j x i = true) ↔ x none = true := by
  constructor
  · intro h
    simpa [fill] using h j m
  intro yes i hi
  simp [fill,hi,yes]

theorem passed (G : Finset I) (j : I) (m : j ∈ G) (x : Option I → Bool)
    (t : Tree I) (away : ∀ i ∈ G, t.omitBit i) :
    (pass t).eval x = t.eval (fill G j x) ∧
    ∀ w, bill (price G w) x (pass t) = bill w (fill G j x) t := by
  induction t with
  | leaf => simp [pass,eval,bill]
  | ask i l r il ir =>
    have h : i ∉ G := fun hi => (away i hi).1 rfl
    have diff : i ≠ j := by rintro rfl; exact h m
    have f : fill G j x i = x (some i) := by simp [fill,diff,h]
    obtain ⟨leq,lc⟩ := il (fun k hk => (away k hk).2.1)
    obtain ⟨req,rc⟩ := ir (fun k hk => (away k hk).2.2)
    simp only [pass,eval,bill,f,price,leq,req,lc,rc,and_self,forall_const]

theorem lift (G : Finset I) (x : Option I → Bool) (t : Tree I) (S : Finset I)
    (fresh : t.fresh) (sub : S ⊆ G) (someLeft : S.Nonempty)
    (away : ∀ i ∈ G, i ∉ S → t.omitBit i) :
    ∃ j ∈ S, (merge S t).eval x = t.eval (fill G j x) ∧
    ∀ w, bill (price G w) x (merge S t) + ∑ i ∈ S, w i ≤
       bill w (fill G j x) t + ∑ i ∈ G, w i := by
  induction t generalizing S with
  | leaf v =>
    obtain ⟨j,hj⟩ := someLeft
    refine ⟨j,hj,rfl,fun w => ?_⟩
    simpa only [merge,bill,zero_add] using (sum_le_sum_of_subset (f := w) sub)
  | ask i l r il ir =>
    obtain ⟨lo,ro,lf,rf⟩ := fresh
    by_cases hi : i ∈ S
    · by_cases last : S.erase i = ∅
      · have si : S = {i} := by
          ext k
          simp only [mem_singleton]
          exact ⟨fun hk => by
            by_contra ne
            have a := mem_erase.mpr ⟨ne,hk⟩
            rw [last] at a
            simp at a,fun e => e.symm ▸ hi⟩
        have rem (k : I) (hk : k ∈ G) : l.omitBit k ∧ r.omitBit k := by
          by_cases ne : k = i
          · exact ne.symm ▸ And.intro lo ro
          exact (away k hk (by simpa only [si,mem_singleton] using ne)).2
        obtain ⟨leq,lc⟩ := passed G i (sub hi) x l (fun k hk => (rem k hk).1)
        obtain ⟨req,rc⟩ := passed G i (sub hi) x r (fun k hk => (rem k hk).2)
        have fi : fill G i x i = x none := by simp [fill]
        refine ⟨i,hi,?_,fun w => ?_⟩
        · simp only [merge,hi,last,if_true,eval,leq,req,fi]
        simp only [merge,hi,last,if_true,bill,price,lc,rc,fi]
        rw [si,sum_singleton]
        omega
      have keep : ∀ k ∈ G, k ∉ S.erase i → r.omitBit k := by
        intro k hk out
        by_cases e : k = i
        · exact e.symm ▸ ro
        exact (away k hk (fun h => out (mem_erase.mpr ⟨e,h⟩))).2.2
      obtain ⟨j,hj,eq,pay⟩ := ir (S.erase i) rf ((erase_subset _ _).trans sub)
        (nonempty_iff_ne_empty.mpr last) keep
      obtain ⟨ne,inside⟩ := mem_erase.mp hj
      have fi : fill G j x i = true := by simp [fill,ne.symm,sub hi]
      refine ⟨j,inside,?_,fun w => ?_⟩
      · simp only [merge,hi,if_true,if_neg last,eval,fi,eq]
      simp only [merge,hi,if_true,if_neg last,bill,fi]
      have e := add_sum_erase S w hi
      have a := pay w
      omega
    have far : i ∉ G := fun m => (away i m hi).1 rfl
    cases val : x (some i) with
    | false =>
      obtain ⟨j,hj,eq,pay⟩ := il S lf sub someLeft (fun k hk h => (away k hk h).2.1)
      have fi : fill G j x i = false := by
        have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
        simp [fill,ne,far,val]
      refine ⟨j,hj,?_,fun w => ?_⟩
      · simp [merge,hi,eval,val,fi,eq]
      simp only [merge,if_neg hi,bill,price,val,fi,Bool.false_eq_true,if_false]
      have e := pay w
      omega
    | true =>
      obtain ⟨j,hj,eq,pay⟩ := ir S rf sub someLeft (fun k hk h => (away k hk h).2.2)
      have fi : fill G j x i = true := by
        have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
        simp [fill,ne,far,val]
      refine ⟨j,hj,?_,fun w => ?_⟩
      · simp [merge,hi,eval,val,fi,eq]
      simp only [merge,if_neg hi,bill,price,val,fi,if_true]
      have e := pay w
      omega

theorem contract (G : Finset I) (x : Option I → Bool) (t : Tree I)
    (fresh : t.fresh) (nonempty : G.Nonempty) :
    ∃ j ∈ G, (merge G t).eval x = t.eval (fill G j x) ∧
    ∀ w, bill (price G w) x (merge G t) ≤ bill w (fill G j x) t := by
  obtain ⟨j,hj,eq,pay⟩ := lift G x t G fresh (Subset.refl _) nonempty
    (fun _ h no => False.elim (no h))
  exact ⟨j,hj,eq,fun w => Nat.le_of_add_le_add_right (pay w)⟩

end CubeTree.GroupGame
