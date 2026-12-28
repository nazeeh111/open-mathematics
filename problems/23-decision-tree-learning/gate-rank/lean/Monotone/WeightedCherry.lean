import Monotone.Slot

/-! Charge a weighted cherry only once at a branching node. Continuing
    subtrees add. This is stronger than the maximum path product bound. -/
namespace CubeTree.WeightedCherry

open Finset Tree Cone Function Slot
variable {I J : Type}

def charge (W : I → ℕ) : Tree I → ℕ
| .leaf _ => 0
| .ask i l r => W i * max 1 (charge W l + charge W r)

variable [DecidableEq I] [Fintype I]

def bound (Q : Partial I) (W : I → ℕ) (F : I → Partial J) (c : ℕ) : Prop :=
  ∃ q, logical Q F q ∧ charge W q * scale W F ≤ c * ∏ i, W i

omit [DecidableEq I] in
theorem save {Q : Partial I} {W : I → ℕ} {F G : I → Partial J} {c d : ℕ}
    (pos : ∀ i, 0 < W i)
    (rep : ∀ y, possible F y → possible G y)
    (share : d * scale W F ≤ c * scale W G)
    (child : bound Q W G d) :
    bound Q W F c := by
  obtain ⟨q,ok,h⟩ := child
  refine ⟨q,fun y b f g => ok y b (rep y f) g,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (scale_pos W G pos)
  calc
    _ = charge W q * scale W G * scale W F := by ring
    _ ≤ d * (∏ i, W i) * scale W F := Nat.mul_le_mul_right _ h
    _ = d * scale W F * (∏ i, W i) := by ring
    _ ≤ c * scale W G * (∏ i, W i) := Nat.mul_le_mul_right _ share
    _ = _ := by ring

theorem no_query {Q : Partial I} {W : I → ℕ} {F : I → Partial J}
    {i : I} {j : J} {a : Bool} {c : ℕ} {t : Tree (I × J)}
    (pos : ∀ i, 0 < W i)
    (can : 0 < v (cut (F i) j a)) (prev : 0 < v (F i))
    (share : t.cherries * v (F i) ≤ c * v (cut (F i) j a))
    (child : bound Q W (fix F i j a) t.cherries) :
    bound Q W F c := by
  have lift (y : I → Bool) (h : possible F y) : possible (fix F i j a) y :=
    keep h (attain can (y i))
  apply save pos lift _ child
  rw [scale_here W F i, scale_cut, ← mul_assoc, ← mul_assoc]
  simp only [ratio, if_neg (ne_of_gt can), if_neg (ne_of_gt prev)]
  exact Nat.mul_le_mul_right _ share

theorem read {Q : Partial I} {W : I → ℕ} {F : I → Partial J}
    {i : I} {j : J} {cost : Bool → ℕ}
    (adm : ∀ k, fits (F k)) (lim : ∀ k, v (F k) ≤ W k)
    (unit : v (F i) = 1) (dead : ∀ a, v (cut (F i) j a) = 0)
    (next : ∀ a, bound Q W (fix F i j a) (cost a)) :
    bound Q W F (max 1 (cost false + cost true)) := by
  have identity (a : Bool) : scale W (fix F i j a) = W i * scale W F := by
    rw [scale_cut, scale_here W F i]
    simp [ratio,dead,unit]
  have each (b : Bool) :
      ∃ (a : Bool) (q : Tree I), has (cut (F i) j a) b ∧
        (∀ y z, possible F y → Q y z → y i = b → q.eval y = z) ∧
        charge W q * (W i * scale W F) ≤ cost a * ∏ k, W k := by
    obtain ⟨a,ha⟩ := choose_side (attain (P := F i) (by omega) b) j
    obtain ⟨q,good,hq⟩ := next a
    refine ⟨a,q,ha,?_,?_⟩
    · intro y z f g e
      exact good y z (keep f (e.symm ▸ ha)) g
    · rwa [identity] at hq
  obtain ⟨a,l,fa,hl,x⟩ := each false
  obtain ⟨b,r,fb,hr,y⟩ := each true
  have neq : a ≠ b := by
    rintro rfl
    exact Bool.false_ne_true (forced (restrict (adm i) j a).1 (dead a) fa fb)
  have add : cost a + cost b = cost false + cost true := by
    cases a <;> cases b <;> simp_all only [ne_eq,not_true_eq_false]
    omega
  refine ⟨.ask i l r,?_,?_⟩
  · intro u z f g
    rw [Tree.eval]
    cases e : u i
    · exact hl u z f g e
    · exact hr u z f g e
  · rw [charge,mul_comm (W i),mul_assoc]
    rcases le_total (charge W l + charge W r) 1 with h|h
    · rw [max_eq_left h, one_mul, ← identity a]
      have lim' (k : I) : v (fix F i j a k) ≤ W k := by
        by_cases hk : k = i
        · subst k; simp [fix,dead]
        · simpa [fix,update_of_ne hk] using lim k
      exact (scale_le W _ lim').trans (by
        simpa using Nat.mul_le_mul_right (∏ k, W k)
          (show 1 ≤ max 1 (cost false + cost true) from le_max_left _ _))
    · rw [max_eq_right h, add_mul]
      have g := Nat.add_le_add x y
      rw [← add_mul (cost a) (cost b), add] at g
      exact g.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

omit [DecidableEq I] in
theorem bound_larger {Q : Partial I} {W : I → ℕ} {F : I → Partial J}
    {a b : ℕ} (h : a ≤ b) (p : bound Q W F a) : bound Q W F b := by
  obtain ⟨q,ok,fee_q⟩ := p
  exact ⟨q,ok,fee_q.trans (Nat.mul_le_mul_right _ h)⟩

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
    simp [charge,cherries]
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
        · exact no_query pos a (by omega)
            ((Nat.mul_le_mul_left _ le).trans (h.trans (Nat.mul_le_mul_right _ add)))
            (branch false)
        · exact no_query pos a (by omega)
            ((Nat.mul_le_mul_left _ le).trans (h.trans (Nat.mul_le_mul_right _ add)))
            (branch true)
      · apply read (i := i) (j := j) (cost := fun a => (if a then r else l).cherries) adm lim (by omega) _ branch
        intro a; cases a <;> omega
    · obtain ⟨z,good⟩ := terminal live
      refine ⟨.leaf z,good,?_⟩
      simp [charge]

/-- The separator may take unrelated values on raw words over an unlabelled
logical input. No agreement on those fibers is required. -/
theorem separator (Q : Partial I) (F : I → Partial J) (t : Tree (I × J))
    (ok : raw Q F t) (adm : ∀ i, fits (F i)) (live : ∀ i, 0 < v (F i)) :
    ∃ q : Tree I, agrees Q q ∧ charge (fun i => v (F i)) q ≤ t.cherries := by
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

end CubeTree.WeightedCherry
