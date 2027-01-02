import Direct.SectionDepthExpand
import Mathlib.Data.Finset.Max

/-!
# From sensitivity to a depth bound for increasing rules

A minimal true word gives a certificate consisting of sensitive ones.
A maximal false word gives the dual certificate. Querying all positions
of a positive certificate removes at least one position from every
compatible negative certificate.
-/

open Finset UniformBarrier
namespace Direct.Section.Depth
open Repetition.Cut

variable {I : Type} [DecidableEq I] {f : Input I → Bool} {p n : ℕ}

/-- On every input giving the specified answer, a set of at most `n`
positions forces that answer. -/
def Certificates (f : Input I → Bool) (b : Bool) (n : ℕ) : Prop :=
  ∀ x, f x = b → ∃ S : Finset I, S.card ≤ n ∧ ∀ y, Agrees S y x → f y = b

private def writeSet (P : Finset I) (y x : Input I) : Input I :=
  fun i => if i ∈ P then y i else x i

private theorem reduced {S P : Finset I} (y x : Input I) {b : Bool}
    (cert : ∀ z, Agrees S z (writeSet P y x) → f z = b) :
    ∀ z, Agrees (S \ P) z x → f (writeSet P y z) = b := by
  intro z eq
  apply cert
  intro i hi
  by_cases inP : i ∈ P
  · simp [writeSet,inP]
  simp [writeSet,inP,eq i (mem_sdiff.mpr ⟨hi,inP⟩)]

private theorem shrink {P : Finset I} {a : Input I}
    (pos : ∀ z, Agrees P z a → f z = true) (neg : Certificates f false (n+1))
    (y : Input I) : Certificates (fun x => f (writeSet P y x)) false n := by
  intro x zero
  obtain ⟨S,small,cert⟩ := neg _ zero
  have strict : S \ P ⊂ S := by
    refine ⟨sdiff_subset, fun sub => ?_⟩
    let z := writeSet P a (writeSet P y x)
    have one : f z = true := pos z fun i hi => by simp [z,writeSet,hi]
    have other : f z = false := cert z fun i hi => by
      have out := (mem_sdiff.mp (sub hi)).2
      simp [z,writeSet,out]
    exact Bool.false_ne_true (other.symm.trans one)
  have lt := card_lt_card strict
  exact ⟨S \ P, by omega, reduced y x cert⟩

private theorem by_certificates (yes : Certificates f true p) (no : Certificates f false n) :
    ∃ t : DT I, depth t ≤ n*p ∧ t.run = f := by
  induction n generalizing f with
  | zero =>
    by_cases h : ∃ x, f x = false
    · obtain ⟨x,hx⟩ := h
      obtain ⟨S,small,cert⟩ := no x hx
      have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero small)
      subst S
      exact ⟨.leaf false, Nat.zero_le _, funext fun y => (cert y (by simp [Agrees])).symm⟩
    push_neg at h
    exact ⟨.leaf true, Nat.zero_le _, funext fun x => by simpa [Tree.run] using (h x).symm⟩
  | succ n ih =>
    by_cases h : ∃ a, f a = true
    · obtain ⟨a,ha⟩ := h
      obtain ⟨P,small,cert⟩ := yes a ha
      have next (y : Input I) : ∃ t : DT I, depth t ≤ n*p ∧
          ∀ x, Agrees P x y → t.run x = f x := by
        have still : Certificates (fun x => f (writeSet P y x)) true p := by
          intro x hx
          obtain ⟨S,le,ok⟩ := yes _ hx
          exact ⟨S \ P, (card_le_card sdiff_subset).trans le, reduced y x ok⟩
        obtain ⟨t,short,eq⟩ := ih still (shrink cert no y)
        refine ⟨t,short,fun x hx => ?_⟩
        have same : writeSet P y x = x := by
          funext i
          by_cases m : i ∈ P
          · simp [writeSet,m,hx i m]
          simp [writeSet,m]
        rw [eq]
        exact congrArg f same
      obtain ⟨t,short,eq⟩ := query_then P next
      rw [Nat.succ_mul]
      exact ⟨t, short.trans (Nat.add_le_add_left small _), eq⟩
    push_neg at h
    exact ⟨.leaf false, Nat.zero_le _, funext fun x => by simpa [Tree.run] using (h x).symm⟩

/-- Uniform bound on the number of sensitive coordinates of any word. -/
def Sensitivity (f : Input I → Bool) (n : ℕ) : Prop :=
  ∀ x (S : Finset I), (∀ i ∈ S, f (Function.update x i (!x i)) ≠ f x) → S.card ≤ n

variable [Fintype I]

theorem sensitive_certificates (inc : Monotone f) (bound : Sensitivity f n) (b : Bool) :
    Certificates f b n := by
  intro x hx
  let K := univ.filter fun i => x i = b
  let word := fun (S : Finset I) (i : I) => if i ∈ S then b else !b
  let C := K.powerset.filter fun S => f (word S) = b
  have eq : word K = x := by
    funext i
    cases e : x i <;> cases b <;> simp [word,K,e]
  have mem : K ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by rw [eq,hx]⟩
  obtain ⟨S,inC,least⟩ := exists_min_image C card ⟨K,mem⟩
  obtain ⟨sub,hit⟩ := mem_filter.mp inC
  have incl := mem_powerset.mp sub
  refine ⟨S, bound (word S) S ?_, fun y same => ?_⟩
  · intro i hi bad
    have del : Function.update (word S) i (!word S i) = word (S.erase i) := by
      funext j
      by_cases e : j = i
      · subst j
        simp [word,hi]
      simp [word,e]
    rw [del,hit] at bad
    have smaller : S.erase i ∈ C :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans incl),bad⟩
    exact (Nat.not_le.mpr (card_erase_lt_of_mem hi)) (least _ smaller)
  · have onS (i : I) (hi : i ∈ S) : y i = b :=
      (same i hi).trans (mem_filter.mp (incl hi)).2
    cases b
    · have h : y ≤ word S := by
        intro i
        by_cases e : i ∈ S
        · simp [word,e,onS i e]
        simp [word,e]
      exact le_antisymm ((inc h).trans hit.le) (Bool.false_le _)
    · have h : word S ≤ y := by
        intro i
        by_cases e : i ∈ S
        · simp [word,e,onS i e]
        simp [word,e]
      exact le_antisymm (Bool.le_true _) (hit.ge.trans (inc h))

theorem depth_of_sensitivity (inc : Monotone f) (bound : Sensitivity f n) :
    ∃ t : DT I, Fresh t blank ∧ t.run = f ∧ depth t ≤ n*n := by
  obtain ⟨t,short,eq⟩ := by_certificates (sensitive_certificates inc bound true)
    (sensitive_certificates inc bound false)
  refine ⟨prune t blank,prune_fresh _ _,?_,(prune_depth _ _).trans short⟩
  funext x
  rw [prune_run _ (show Fits blank x from by simp [Fits,blank]),eq]

end Direct.Section.Depth
