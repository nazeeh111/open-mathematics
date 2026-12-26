import Monotone.Cone
import Monotone.ClassSum
import Monotone.Interleave

/-! A raw separator of a partial relation on disjoint blocks gives a
logical separator. This file uses unrestricted comparison trees.
Unknown points of the quotient impose no constraint at all. -/

namespace CubeTree.Slot
open Finset Tree Cone Function

variable {I J : Type}

def fits (P : Partial J) := ∃ t : Tree J, agrees P t

def values (P : Partial J) : Set ℕ :=
  {k | ∃ t : Tree J, agrees P t ∧ t.cherries = k}

noncomputable def v (P : Partial J) : ℕ := sInf (values P)

theorem optimal {P : Partial J} (h : fits P) :
    ∃ t : Tree J, agrees P t ∧ t.cherries = v P := by
  obtain ⟨t, ok⟩ := h
  exact Nat.sInf_mem (show (values P).Nonempty from ⟨_,t,ok,rfl⟩)

theorem lower {P : Partial J} {t : Tree J} (ok : agrees P t) :
    v P ≤ t.cherries :=
  Nat.sInf_le (show t.cherries ∈ values P from ⟨t,ok,rfl⟩)

theorem restrict {P : Partial J} (h : fits P) (j : J) (a : Bool) :
    fits (cut P j a) ∧ v (cut P j a) ≤ v P := by
  obtain ⟨t,ok,e⟩ := optimal h
  have good : agrees (cut P j a) t := fun x b h => ok x b h.1
  exact ⟨⟨t,good⟩,(lower good).trans e.le⟩

theorem join {P : Partial J} (h : fits P) (j : J) :
    v P ≤ max 1 (v (cut P j false) + v (cut P j true)) := by
  obtain ⟨l,hl,el⟩ := optimal (restrict h j false).1
  obtain ⟨r,hr,er⟩ := optimal (restrict h j true).1
  have ok : agrees P (.ask j l r) := by
    intro x b hx
    rw [Tree.eval]
    cases e : x j
    · exact hl x b ⟨hx,e⟩
    · exact hr x b ⟨hx,e⟩
  simpa only [cherries,el,er] using lower ok

theorem forced {P : Partial J} (h : fits P) (dead : v P = 0)
    {a b : Bool} (x : has P a) (y : has P b) : a = b := by
  obtain ⟨t,ok,e⟩ := optimal h
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  cases t with
  | leaf c => exact (ok x a hx).symm.trans (ok y b hy)
  | ask i l r => simp only [cherries] at e; omega

theorem attain {P : Partial J} (h : 0 < v P) (b : Bool) : has P b := by
  by_contra miss
  have ok : agrees P (.leaf (!b)) := by
    intro x a hx
    have ne : a ≠ b := by rintro rfl; exact miss ⟨x,hx⟩
    cases a <;> cases b <;> simp_all [Tree.eval]
  exact Nat.not_le.mpr h (show v P ≤ 0 from lower ok)

theorem choose_side {P : Partial J} {b : Bool} (h : has P b) (j : J) :
    ∃ z, has (cut P j z) b := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x j,x,hx,rfl⟩

def possible (F : I → Partial J) (y : I → Bool) :=
  ∀ i, has (F i) (y i)

def both (Q : Partial I) (F : I → Partial J) :=
  ∀ b, ∃ y, possible F y ∧ Q y b

def raw (Q : Partial I) (F : I → Partial J) (t : Tree (I × J)) :=
  ∀ (x : I → J → Bool) (y : I → Bool) (b : Bool),
    (∀ i, F i (x i) (y i)) → Q y b → t.eval (uncurry x) = b

def logical (Q : Partial I) (F : I → Partial J) (q : Tree I) :=
  ∀ y b, possible F y → Q y b → q.eval y = b

def fee (W : I → ℕ) : Tree I → ℕ
| .leaf _ => 1
| .ask i l r => W i * max (fee W l) (fee W r)

theorem terminal {Q : Partial I} {F : I → Partial J} (h : ¬ both Q F) :
    ∃ c, logical Q F (.leaf c) := by
  obtain ⟨a,ha⟩ := not_forall.mp h
  refine ⟨!a,?_⟩
  intro y b f g
  have ne : b ≠ a := by rintro rfl; exact ha ⟨y,f,g⟩
  cases a <;> cases b <;> simp_all [Tree.eval]

theorem live_raw {Q : Partial I} {F : I → Partial J} {t : Tree (I × J)}
    (h : both Q F) (ok : raw Q F t) : 0 < t.cherries := by
  cases t with
  | leaf c =>
    obtain ⟨y,hy,g⟩ := h (!c)
    unfold possible has at hy
    choose x hx using hy
    have e : c = !c := ok x y (!c) hx g
    cases c <;> contradiction
  | ask => simp [cherries]

variable [DecidableEq I]

theorem step_raw {Q : Partial I} {F : I → Partial J} {l r : Tree (I × J)} {i : I} {j : J}
    (ok : raw Q F (.ask (i,j) l r)) (a : Bool) :
    raw Q (fix F i j a) (if a then r else l) := by
  intro x y b hx g
  have h : cut (F i) j a (x i) (y i) := by simpa [fix] using hx i
  have e := ok x y b (by
    intro k
    by_cases ne : k = i
    · subst k; exact h.1
    · simpa [fix,update_of_ne ne] using hx k) g
  cases a <;> simpa [Tree.eval,uncurry,h.2] using e

theorem keep {F : I → Partial J} {y : I → Bool} {i : I} {j : J} {a : Bool}
    (f : possible F y) (p : has (cut (F i) j a) (y i)) :
    possible (fix F i j a) y := by
  intro k
  by_cases ne : k = i
  · subst k; simpa [fix] using p
  · simpa [fix,update_of_ne ne] using f k

noncomputable def ratio (W : I → ℕ) (i : I) (P : Partial J) : ℕ :=
  if v P = 0 then W i else v P

variable [Fintype I]

noncomputable def scale (W : I → ℕ) (F : I → Partial J) :=
  Interleave.total (ratio W) univ F

omit [DecidableEq I] in
theorem scale_le (W : I → ℕ) (F : I → Partial J) (lim : ∀ i, v (F i) ≤ W i) :
    scale W F ≤ ∏ i, W i := by
  apply Reserve.ordered_cost univ (fun i => ratio W i (F i)) W
  intro i
  unfold ratio
  split
  · exact le_rfl
  · exact lim i

theorem scale_cut (W : I → ℕ) (F : I → Partial J) (i : I) (j : J) (a : Bool) :
    scale W (fix F i j a) = ratio W i (cut (F i) j a) *
      Interleave.total (ratio W) (univ.erase i) F := by
  exact Interleave.change (ratio W) F i _ (mem_univ i)

theorem scale_here (W : I → ℕ) (F : I → Partial J) (i : I) :
    scale W F = ratio W i (F i) * Interleave.total (ratio W) (univ.erase i) F :=
  (mul_prod_erase univ (fun j => ratio W j (F j)) (mem_univ i)).symm

omit [DecidableEq I] in
theorem scale_pos (W : I → ℕ) (F : I → Partial J) (pos : ∀ i, 0 < W i) :
    0 < scale W F := by
  classical
  have h := Interleave.payout univ (fun _ => 1) (ratio W) F (by
    intro i _
    have p := pos i
    change 1 ≤ ratio W i (F i)
    unfold ratio
    split <;> omega)
  change 1 ≤ scale W F
  simpa [scale] using h

def bound (Q : Partial I) (W : I → ℕ) (F : I → Partial J) (c : ℕ) : Prop :=
  ∃ q, logical Q F q ∧ fee W q * scale W F ≤ max 1 c * ∏ i, W i

omit [DecidableEq I] in
theorem save {Q : Partial I} {W : I → ℕ} {F G : I → Partial J} {c d : ℕ}
    (pos : ∀ i, 0 < W i)
    (rep : ∀ y, possible F y → possible G y)
    (share : max 1 d * scale W F ≤ max 1 c * scale W G)
    (child : bound Q W G d) :
    bound Q W F c := by
  obtain ⟨q,ok,h⟩ := child
  refine ⟨q,fun y b f g => ok y b (rep y f) g,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (scale_pos W G pos)
  calc
    _ = fee W q * scale W G * scale W F := by ring
    _ ≤ max 1 d * (∏ i, W i) * scale W F := Nat.mul_le_mul_right _ h
    _ = max 1 d * scale W F * (∏ i, W i) := by ring
    _ ≤ max 1 c * scale W G * (∏ i, W i) := Nat.mul_le_mul_right _ share
    _ = _ := by ring

theorem no_query {Q : Partial I} {W : I → ℕ} {F : I → Partial J}
    {i : I} {j : J} {a : Bool} {c : ℕ} {t : Tree (I × J)}
    (pos : ∀ i, 0 < W i) (live : both Q F)
    (ok : raw Q (fix F i j a) t)
    (can : 0 < v (cut (F i) j a)) (prev : 0 < v (F i))
    (share : t.cherries * v (F i) ≤ c * v (cut (F i) j a))
    (child : bound Q W (fix F i j a) t.cherries) :
    bound Q W F c := by
  have lift (y : I → Bool) (h : possible F y) : possible (fix F i j a) y :=
    keep h (attain can (y i))
  have h := live_raw (Q := Q) (F := fix F i j a) (by
    intro b
    obtain ⟨y,f,g⟩ := live b
    exact ⟨y,lift y f,g⟩) ok
  apply save pos lift _ child
  rw [max_eq_right (show 1 ≤ t.cherries from h),scale_here W F i, scale_cut, ← mul_assoc, ← mul_assoc]
  simp only [ratio, if_neg (ne_of_gt can), if_neg (ne_of_gt prev)]
  exact Nat.mul_le_mul_right _ (share.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))

theorem paid_query {Q : Partial I} {W : I → ℕ} {F : I → Partial J}
    {i : I} {j : J} {c : ℕ}
    (unit : v (F i) = 1) (dead : ∀ a, v (cut (F i) j a) = 0)
    (next : ∀ a, bound Q W (fix F i j a) c) :
    bound Q W F c := by
  have each (b : Bool) :
      ∃ q : Tree I, (∀ y z, possible F y → Q y z → y i = b → q.eval y = z) ∧
        W i * fee W q * scale W F ≤ max 1 c * ∏ k, W k := by
    obtain ⟨a,ha⟩ := choose_side (attain (P := F i) (by omega) b) j
    obtain ⟨q,good,fee_q⟩ := next a
    refine ⟨q,?_,?_⟩
    · intro y z f g e
      exact good y z (keep f (e.symm ▸ ha)) g
    · rw [scale_cut] at fee_q
      rw [scale_here W F i]
      simp only [ratio, unit, dead, if_true, Nat.one_ne_zero, if_false,one_mul] at fee_q ⊢
      rw [mul_comm (W i),mul_assoc]
      exact fee_q
  obtain ⟨l,hl,x⟩ := each false
  obtain ⟨r,hr,y⟩ := each true
  refine ⟨.ask i l r,?_,?_⟩
  · intro u b f g
    rw [Tree.eval]
    cases e : u i
    · exact hl u b f g e
    · exact hr u b f g e
  · rw [fee]
    rcases le_total (fee W l) (fee W r) with h|h
    · rw [max_eq_right h]; exact y
    · rw [max_eq_left h]; exact x

omit [DecidableEq I] in
theorem bound_larger {Q : Partial I} {W : I → ℕ} {F : I → Partial J}
    {a b : ℕ} (h : a ≤ b) (p : bound Q W F a) : bound Q W F b := by
  obtain ⟨q,ok,fee_q⟩ := p
  exact ⟨q,ok,fee_q.trans (Nat.mul_le_mul_right _ (max_le_max le_rfl h))⟩

theorem simulate (Q : Partial I) (W : I → ℕ) (pos : ∀ i, 0 < W i)
    (t : Tree (I × J)) (F : I → Partial J)
    (ok : raw Q F t) (adm : ∀ i, fits (F i)) (lim : ∀ i, v (F i) ≤ W i) :
    bound Q W F t.cherries := by
  classical
  induction t generalizing F with
  | leaf b =>
    have no : ¬both Q F := fun h => Nat.lt_irrefl 0 (live_raw h ok)
    obtain ⟨z,good⟩ := terminal no
    refine ⟨.leaf z,good,?_⟩
    simpa [fee,cherries] using scale_le W F lim
  | ask p l r left right =>
    obtain ⟨i,j⟩ := p
    let c := max 1 (l.cherries + r.cherries)
    change bound Q W F c
    by_cases live : both Q F
    · have branch (a : Bool) :
          bound Q W (fix F i j a) (if a then r else l).cherries := by
        have hfits (k : I) : fits (fix F i j a k) := by
          by_cases h : k = i
          · subst k; simpa [fix] using (restrict (adm i) j a).1
          · simpa [fix,update_of_ne h] using adm k
        have hlim (k : I) : v (fix F i j a k) ≤ W k := by
          by_cases h : k = i
          · subst k; simpa [fix] using (restrict (adm i) j a).2.trans (lim i)
          · simpa [fix,update_of_ne h] using lim k
        cases a
        · exact left _ (step_raw ok false) hfits hlim
        · exact right _ (step_raw ok true) hfits hlim
      have slack (a : Bool) : bound Q W (fix F i j a) c := by
        apply bound_larger _ (branch a)
        unfold c
        cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      by_cases zero : v (F i) = 0
      · obtain ⟨y,hy,_⟩ := live false
        obtain ⟨a,ha⟩ := choose_side (hy i) j
        have dead : v (cut (F i) j a) = 0 := Nat.eq_zero_of_le_zero
          ((restrict (adm i) j a).2.trans zero.le)
        apply save pos _ _ (slack a)
        · intro u hu
          have e := forced (adm i) zero (hy i) (hu i)
          exact keep hu (e ▸ ha)
        · rw [scale_here W F i,scale_cut]
          simp only [ratio,zero,dead,if_true,le_refl]
      have split := join (adm i) j
      by_cases some : 0 < v (cut (F i) j false) + v (cut (F i) j true)
      · have le : v (F i) ≤ v (cut (F i) j false) + v (cut (F i) j true) := by omega
        have add : l.cherries + r.cherries ≤ c := le_max_right _ _
        rcases Reserve.select l.cherries r.cherries _ _ some with ⟨a,h⟩|⟨a,h⟩
        · exact no_query pos live (step_raw ok false) a (by omega)
            ((Nat.mul_le_mul_left _ le).trans (h.trans (Nat.mul_le_mul_right _ add)))
            (branch false)
        · exact no_query pos live (step_raw ok true) a (by omega)
            ((Nat.mul_le_mul_left _ le).trans (h.trans (Nat.mul_le_mul_right _ add)))
            (branch true)
      · apply paid_query (i := i) (j := j) (by omega) _ slack
        intro a; cases a <;> omega
    · obtain ⟨z,good⟩ := terminal live
      refine ⟨.leaf z,good,?_⟩
      rw [fee,one_mul]
      exact (scale_le W F lim).trans (by
        simpa using Nat.mul_le_mul_right (∏ i, W i) (show 1 ≤ max 1 c from le_max_left _ _))

/-- The separator may take unrelated values on raw words over an unlabelled
logical input. No agreement on those fibers is required. -/
theorem separator (Q : Partial I) (F : I → Partial J) (t : Tree (I × J))
    (ok : raw Q F t) (adm : ∀ i, fits (F i)) (live : ∀ i, 0 < v (F i)) :
    ∃ q : Tree I, agrees Q q ∧ fee (fun i => v (F i)) q ≤ max 1 t.cherries := by
  let w := fun i => v (F i)
  obtain ⟨q,h,g⟩ := simulate Q w live t F ok adm (fun _ => le_rfl)
  refine ⟨q,fun y b p => h y b (fun i => attain (live i) (y i)) p,?_⟩
  have e : scale w F = ∏ i, w i := by
    apply prod_congr rfl
    intro i _
    simp [ratio,w,ne_of_gt (live i)]
  have p := scale_pos w F live
  rw [e] at p g
  exact Nat.le_of_mul_le_mul_right g p

end CubeTree.Slot
