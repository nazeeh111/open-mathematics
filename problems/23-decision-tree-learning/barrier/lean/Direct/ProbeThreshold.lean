import Direct.ProbeCap
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.ZMod.Basic

/-! The threshold for any finite depth bound. A graph with fewer
than h² missing edges has a grid clique. A reader of depth q is
determined by its values on graphs with at most q missing edges.
We prove the latter fact using parity sums over edge subsets. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Probe.Threshold

variable {h d s q : ℕ} {I : Type}

def remove (G : Graph h) (T : Finset (Edge h)) : Graph h :=
  fun e => if e ∈ T then false else G e

def bit (x : Bool) : ZMod 2 := if x then 1 else 0

theorem add_edge (G : Graph h) (T : Finset (Edge h)) (e : Edge h) :
    remove G (insert e T) = remove (remove G {e}) T := by
  funext i
  by_cases ie : i = e <;> simp [remove,ie]

theorem cancel (r : Reader h) (G : Graph h) (U : Finset (Edge h))
    (small : r.cost < U.card) :
    ∑ T ∈ U.powerset, bit (r.run (remove G T)) = 0 := by
  induction r generalizing G U
  ·
    rename_i b
    have pos : 0 < U.card := small
    obtain ⟨e,he⟩ := card_pos.mp pos
    rw [← insert_erase he,sum_powerset_insert (show e ∉ U.erase e by simp)]
    simp only [Reader.run, sum_const, nsmul_eq_mul]
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide,zero_mul]
  rename_i e go ih
  rw [Reader.cost] at small
  have less : ∀ v, 1+(go v).cost < U.card := by intro v; cases v <;> omega
  by_cases seen : e ∈ U
  ·
    let V := U.erase e
    have miss : e ∉ V := by simp [V]
    have fits : ∀ v, (go v).cost < V.card := by intro v; unfold V; rw [card_erase_of_mem seen]; specialize less v; omega
    rw [← insert_erase seen,sum_powerset_insert miss]
    rw [← zero_add (0 : ZMod 2)]
    congr 1
    ·
      refine Eq.trans ?_ (ih (G e) G V (fits (G e)))
      apply sum_congr rfl
      intro T hT
      have out : e ∉ T := fun he => miss (mem_powerset.mp hT he)
      simp [Reader.run,remove,out]
    refine Eq.trans ?_ (ih false (remove G {e}) V (fits false))
    apply sum_congr rfl
    intro T _
    have no : remove G (insert e T) e = false := by simp [remove]
    simp only [Reader.run,no,add_edge]
  refine Eq.trans ?_ (ih (G e) G U (by specialize less (G e); omega))
  apply sum_congr rfl
  intro T hT
  have out : e ∉ T := fun he => seen (mem_powerset.mp hT he)
  simp [Reader.run,remove,out]

def full (h : ℕ) : Graph h := fun _ => true

theorem determine (p r : Reader h) (lp : p.cost ≤ q) (lr : r.cost ≤ q)
    (S : Finset (Edge h))
    (eq : ∀ U ⊆ S, U.card ≤ q →
      p.run (remove (full h) U) = r.run (remove (full h) U))
    (U : Finset (Edge h)) (sub : U ⊆ S) : p.run (remove (full h) U) = r.run (remove (full h) U) := by
  induction U using Finset.strongInductionOn
  rename_i U ih
  by_cases few : U.card ≤ q
  ·
    exact eq U sub few
  let measure := fun (z : Reader h) (T : Finset (Edge h)) => bit (z.run (remove (full h) T))
  have last : U ∈ U.powerset := mem_powerset.mpr (Subset.refl _)
  have rest : ∑ T ∈ U.powerset.erase U, measure p T = ∑ T ∈ U.powerset.erase U, measure r T := by
    apply sum_congr rfl
    intro T ht
    have mem := mem_erase.mp ht
    exact congrArg bit (ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp mem.2,mem.1⟩) ((mem_powerset.mp mem.2).trans sub))
  have both : ∑ T ∈ U.powerset, measure p T = ∑ T ∈ U.powerset, measure r T := (cancel p _ _ (by omega)).trans (cancel r _ _ (by omega)).symm
  rw [← sum_erase_add _ _ last,← sum_erase_add _ (measure r) last,rest] at both
  have same := add_left_cancel both
  change bit _ = bit _ at same
  have inj : Function.Injective bit := by
    intro x y hxy
    cases x <;> cases y <;> simp [bit] at *
  exact inj same

theorem unique (p r : Reader h) (lp : p.cost ≤ q) (lr : r.cost ≤ q)
    (S : Finset (Edge h))
    (eq : ∀ U ⊆ S, U.card ≤ q →
      p.run (remove (full h) U) = r.run (remove (full h) U))
    (G : Graph h) (sub : ∀ e, G e = false → e ∈ S) : p.run G = r.run G := by
  let U := univ.filter fun e => G e = false
  have express : remove (full h) U = G := by
    funext e
    cases val : G e <;> simp [remove,full,U,val]
  simpa only [express] using determine p r lp lr S eq U (fun i hi => sub i (mem_filter.mp hi).2)

/-- Overwrite two rows. Their old values can be read from the
missing edge, so two new column choices can be stored for free. -/
def changePair (e : Edge h) (ab : Fin h × Fin h) (w : Assignment h) : Assignment h :=
  fun i => if i = e.1.1 then ab.1 else if i = e.2.1 then ab.2 else w i

def restore (e : Edge h) (w : Assignment h) : Assignment h × (Fin h × Fin h) :=
  (changePair e (e.1.2,e.2.2) w,(w e.1.1,w e.2.1))

theorem undo {e : Edge h} {w : Assignment h} (ij : e.1.1 < e.2.1)
    (left : w e.1.1 = e.1.2) (right : w e.2.1 = e.2.2) (ab : Fin h × Fin h) :
    restore e (changePair e ab w) = (w,ab) := by
  apply Prod.ext
  ·
    funext i
    by_cases a : i = e.1.1
    · simp [restore,changePair,a,left]
    by_cases b : i = e.2.1 <;> simp [restore,changePair,a,b,right,ij.ne']
  simp [restore,changePair,ij.ne']

theorem dense (U : Finset (Edge h)) (few : U.card < h*h) :
    ∃ w, Clique (remove (full h) U) w := by
  by_contra no
  have hit : ∀ w : Assignment h, ∃ e : ↥U, e.val.1.1 < e.val.2.1 ∧
      w e.val.1.1 = e.val.1.2 ∧ w e.val.2.1 = e.val.2.2 := by
    intro w
    by_contra avoid
    apply no
    refine ⟨w,?_⟩
    intro i j lt
    have out : ((i,w i),(j,w j)) ∉ U := fun mem => avoid ⟨⟨_,mem⟩,lt,rfl,rfl⟩
    simp [remove,full,out]
  choose edge first left right using hit
  let save : Assignment h × (Fin h × Fin h) → ↥U × Assignment h := fun x =>
    (edge x.1,changePair (edge x.1) x.2 x.1)
  let back : ↥U × Assignment h → Assignment h × (Fin h × Fin h) := fun x => restore x.1 x.2
  have inv : Function.LeftInverse back save := by
    rintro ⟨w,ab⟩
    exact undo (first w) (left w) (right w) ab
  have rate := Fintype.card_le_of_injective save inv.injective
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at rate
  rw [mul_comm U.card] at rate
  have pos : 0 < Fintype.card (Assignment h) := Fintype.card_pos_iff.mpr ⟨id⟩
  exact (not_le.mpr few) (Nat.le_of_mul_le_mul_left rate pos)

def tests (S : Finset (Edge h)) (q : ℕ) := S.powerset.filter (fun U => U.card ≤ q)

/-- Only graphs obtained from the complete graph by removing at most q
edges in S are needed. Take S to be the set of potential cross-row
edges or just the missing edges of G. -/
theorem bound (p : Input I → Reader h) (cost : ∀ x, (p x).cost ≤ q) (small : q < h*h)
    (yes : YesCost (fun G x => (p x).run G) d s)
    (S : Finset (Edge h)) (G : Graph h) (sub : ∀ e, G e = false → e ∈ S) :
    Bounded (fun x => (p x).run G) ((tests S q).card*d) (s^(tests S q).card) := by
  let f := fun (U : Finset (Edge h)) (x : Input I) => (p x).run (remove (full h) U)
  let obs := fun x => (tests S q).filter fun U => f U x = true
  let out := fun Z => decide (∃ x, obs x = Z ∧ (p x).run G = true)
  have good : ∀ U ∈ tests S q, Bounded (f U) d s := by
    intro U ht
    exact yes _ (dense U (lt_of_le_of_lt (mem_filter.mp ht).2 small))
  have tree := evaluate (tests S q) f good out
  have correct : (fun x => out (obs x)) = fun x => (p x).run G := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [show out (obs x) = true ↔ ∃ y, obs y = obs x ∧ (p y).run G = true from decide_eq_true_iff]
    constructor
    ·
      rintro ⟨y,same,hit⟩
      refine (unique (p x) (p y) (cost x) (cost y) S ?_ G sub).trans hit
      intro U incl few
      have ht : U ∈ tests S q := mem_filter.mpr ⟨mem_powerset.mpr incl,few⟩
      have iff : U ∈ obs x ↔ U ∈ obs y := by rw [same]
      apply Bool.eq_iff_iff.mpr
      simpa only [obs,mem_filter,ht,true_and] using iff
    exact fun hit => ⟨x,rfl,hit⟩
  exact correct ▸ tree

/-- The path of an ordinary prediction tree at a point. -/
def path [DecidableEq I] (x : Input I) : UniformBarrier.Tree I → Finset I
  | .leaf _ => ∅
  | .ask i l r => insert i (if x i then path x r else path x l)

theorem path_le [DecidableEq I] (x : Input I) (t : UniformBarrier.Tree I) :
    (path x t).card ≤ height t := by
  induction t
  ·
    simp [path,height]
  rename_i i l r left right
  rw [path,height]
  apply (card_insert_le _ _).trans
  cases hx : x i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem path_same [DecidableEq I] (x y : Input I) (t : UniformBarrier.Tree I)
    (ok : ∀ i ∈ path x t, y i = x i) : t.run y = t.run x := by
  induction t
  ·
    rfl
  rename_i i l r left right
  rw [path] at ok
  have bit := ok i (mem_insert_self _ _)
  rw [UniformBarrier.Tree.run,UniformBarrier.Tree.run,bit]
  have rest := fun j hj => ok j (mem_insert_of_mem hj)
  cases test : x i <;> simp only [test,Bool.false_eq_true,if_false,if_true] at rest ⊢ <;> first | exact left rest | exact right rest

def scan (a z : Bool) : List (Edge h) → Reader h
  | [] => .give (a != z)
  | e :: tail => .ask e (fun v => if v then .give z else scan a z tail)

theorem scan_cost (a z : Bool) (L : List (Edge h)) : (scan a z L).cost ≤ L.length := by
  induction L
  ·
    simp [scan,Reader.cost]
  simp [scan,Reader.cost]
  omega

theorem scan_value (a z : Bool) (G : Graph h) (L : List (Edge h)) :
    (scan a z L).run G = ((a && decide (∀ e ∈ L, G e = false)) != z) := by
  induction L
  ·
    simp [scan,Reader.run]
  rename_i e rest ih
  cases val : G e <;> simp [scan,Reader.run,val,ih]

def between (i j : Fin h) : Finset (Edge h) :=
  (univ : Finset (Fin h × Fin h)).image (fun ab => ((i,ab.1),(j,ab.2)))

def extra {m : ℕ} (x : Input (Option (Fin m))) := decide (∀ a, x (some a) = true)

def exampleReader {m : ℕ} (i j : Fin h) (x : Input (Option (Fin m))) : Reader h :=
  scan (extra x) (x none) (between i j).toList

theorem value {m : ℕ} (i j : Fin h) (G : Graph h) (x : Input (Option (Fin m))) :
    (exampleReader i j x).run G = target none extra (fun _ => between i j) G x := by
  simp [exampleReader,scan_value,target]

theorem cheap {m : ℕ} (i j : Fin h) (ij : i < j) :
    YesCost (I := Option (Fin m)) (fun G x => (exampleReader i j x).run G) 1 2 := by
  rintro G ⟨w,clique⟩
  refine ⟨.ask none (.leaf false) (.leaf true),by simp [height],by simp [UniformBarrier.Tree.leaves],?_⟩
  funext x
  have seen : ¬∀ e ∈ between i j, G e = false := by
    intro no
    have mem : ((i,w i),(j,w j)) ∈ between i j := mem_image.mpr ⟨(w i,w j),mem_univ _,rfl⟩
    exact Bool.false_ne_true ((no _ mem).symm.trans (clique i j ij))
  simp only [value,target,decide_eq_false seen,Bool.and_false]
  simp [UniformBarrier.Tree.run]

theorem hard {m : ℕ} (i j : Fin h) (t : UniformBarrier.Tree (Option (Fin m)))
    (exactly : ∀ x, t.run x = (exampleReader i j x).run (fun _ => false)) :
    m+1 ≤ height t := by
  let hi : Input (Option (Fin m)) := fun _ => true
  have all : univ ⊆ path hi t := by
    intro e ue
    clear ue
    by_contra miss
    let y : Input (Option (Fin m)) := fun k => if k = e then false else true
    have same := path_same hi y t (fun a ha => if_neg (show a ≠ e from fun eq => miss (eq ▸ ha)))
    rw [exactly,exactly,value,value] at same
    cases e
    ·
      simp [target,extra,y,hi] at same
    rename_i a
    have fails : ¬∀ b, y (some b) = true := fun h => by simpa [y] using h a
    simp [target,extra,fails,hi,y] at same
  simpa only [card_univ,Fintype.card_option,Fintype.card_fin] using (card_le_card all).trans (path_le hi t)

/-- At h² probes there is no such bound, even within the signed family.
The integer m is arbitrary. Every yes graph has a one-query tree. -/
theorem boundary (rows : 2 ≤ h) (available : h*h ≤ q) (m : ℕ) :
    ∃ p : Input (Option (Fin m)) → Reader h, (∀ x, (p x).cost ≤ q) ∧
      YesCost (fun G x => (p x).run G) 1 2 ∧
      ∀ t : UniformBarrier.Tree (Option (Fin m)),
        (∀ x, t.run x = (p x).run (fun _ => false)) → m+1 ≤ height t := by
  let i : Fin h := ⟨0,by omega⟩
  let j : Fin h := ⟨1,by omega⟩
  refine ⟨exampleReader i j,?_,cheap i j (show i < j from Nat.zero_lt_succ 0),hard i j⟩
  intro x
  apply (scan_cost _ _ _).trans
  rw [length_toList]
  apply le_trans _ available
  apply card_image_le.trans
  simp

end Direct.Probe.Threshold
