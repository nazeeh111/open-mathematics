import MarkerWalk
import RectangleLink

/-! Realizing the three lanes on a single fixed map with uniform seams. -/
namespace ThreeRows.Marks
open MapFolding.UniversalOrder
open Rectangles

def key (n : Nat) (v : Code) (i : Nat) :=
  let h := lane (walk v) i
  h.toNat * (n+1) + (if h%2 = 0 then i else n-i)

variable {n i j : Nat} {v : Code}

theorem strict (hi : i < n) (hj : j < n)
    (h : Below (walk v) i j) : key n v i < key n v j := by
  have nn := (walk_info v i).2.1
  simp only [key]
  rcases h with a | ⟨a,b⟩
  · have size : (lane (walk v) i).toNat + 1 ≤ (lane (walk v) j).toNat := by omega
    have c := Nat.mul_le_mul_right (n+1) size
    rw [Nat.succ_mul] at c
    split <;> split <;> omega
  · rw [← a]
    split <;> omega

theorem reflects (hi : i < n) (hj : j < n)
    (h : key n v i < key n v j) : Below (walk v) i j := by
  have ne : i ≠ j := by intro e; subst i; exact Nat.lt_irrefl _ h
  rcases (below_strict_total_order (walk v)).2.2 i j ne with b|b
  · exact b
  · exact False.elim (Nat.lt_asymm h (strict hj hi b))

def line (n : Nat) : Sheet :=
  ⟨1,n,fun _ c => decide (c%16 < 8),fun _ c => c%2 == 0⟩

def basic (n : Nat) (v : Code) (x : Point) := key n v x.col

private theorem ends {x y : Point} {p : Nat} (e : Edge (line n) x y p) :
    ∃ i, i+1 < n ∧ p = i%2 ∧
        ((x.col = i ∧ y.col = i+1) ∨ (x.col = i+1 ∧ y.col = i)) := by
  cases e with
  | @across r c hr hc =>
    refine ⟨c,hc,rfl,?_⟩
    cases (line n).east r c <;> simp [early,late]
  | down hr => change _ + 1 < 1 at hr; omega

theorem basic_valid (n : Nat) (v : Code) : Valid (line n) (basic n v) := by
  constructor
  · rintro ⟨r,i⟩ ⟨s,j⟩ ⟨hr,hi⟩ ⟨hs,hj⟩ eq
    change r < 1 at hr
    change s < 1 at hs
    change i < n at hi
    change j < n at hj
    change key n v i = key n v j at eq
    suffices i = j by rw [show r = s by omega,this]
    by_cases ne : i = j
    · exact ne
    rcases (below_strict_total_order (walk v)).2.2 i j ne with b|b
    · exact False.elim (Nat.ne_of_lt (strict hi hj b) eq)
    · exact False.elim (Nat.ne_of_lt (strict hj hi b) eq.symm)
  · intro x y p e
    cases e with
    | @across r c hr hc =>
      change c+1 < n at hc
      have d := (walk_info v c).2.2
      by_cases h : c%16 < 8
      · rw [if_pos h] at d
        simpa only [early,late,line,decide_eq_true h,if_true,basic] using
          strict (show c < n by omega) hc d
      · rw [if_neg h] at d
        simp [line,early,late,h,basic]
        exact strict hc (by omega) d
    | down hr => change _ + 1 < 1 at hr; omega
  · intro x y z w p a b bad
    obtain ⟨i,hi,ip,e⟩ := ends a
    obtain ⟨j,hj,jp,f⟩ := ends b
    have bounds : x.col < n ∧ y.col < n ∧ z.col < n ∧ w.col < n := by omega
    obtain ⟨u,r,t⟩ := bad
    simp only [basic] at u r t
    have ne : i ≠ j := by
      intro eq
      have eq₁ : x.col = z.col ∨ z.col = y.col := by omega
      rcases eq₁ with eq' | eq'
      · rw [eq'] at u; exact Nat.lt_irrefl _ u
      · rw [eq'] at r; exact Nat.lt_irrefl _ r
    apply no_same_parity_alternation (walk v) (fun d => (walk_info v d).1)
      ne (ip.symm.trans jp) e f
    exact ⟨reflects bounds.1 bounds.2.2.1 u,
      reflects bounds.2.2.1 bounds.2.1 r,reflects bounds.2.1 bounds.2.2.2 t⟩

def pattern (n : Nat) : MapFolding.Assignment n where
  horizontalMountain := fun a => a.1.val == 0
  verticalMountain := fun a =>
    (((a.1.val+a.2.val)%2 == 0) == decide (a.2.val%16 < 8))

def levels (n : Nat) (v : Code) :=
  expand (extra (line n)) (expand (line n) (basic n v))

theorem above (v : Code) (r s : Nat) (hi : i < n) (hj : j < n)
    (h : Below (walk v) i j) : levels n v ⟨r,i⟩ < levels n v ⟨s,j⟩ := by
  have t := strict hi hj h
  have b := bit (extra (line n)) ⟨r,i⟩
  have c := bit (line n) (collapse (extra (line n)) ⟨r,i⟩)
  have col (m : Sheet) (z : Point) : (collapse m z).col = z.col := by
    unfold collapse; split <;> rfl
  simp only [levels,expand,basic,col]
  omega

private theorem visible {x y : Point} {p : Nat} (e : Edge (asSheet (pattern n)) x y p) :
    Edge (extra (extra (line n))) x y p := by
  cases e with
  | @across r c hr hc =>
    have d : (asSheet (pattern n)).east r c = (extra (extra (line n))).east r c := by
      have h : c < n-1 := by change c+1 < n at hc; omega
      change r < 3 at hr
      simp only [asSheet, Physical.eastBit, pattern, dif_pos (And.intro hr h),extra,line]
      cases ((r+c)%2 == 0) <;> cases decide (c%16 < 8) <;> simp
    rw [d]
    exact Edge.across hr hc
  | @down r c hr hc =>
    have d : (asSheet (pattern n)).south r c = (extra (extra (line n))).south r c := by
      change r+1 < 3 at hr
      have h : r < 2 := by omega
      change c < n at hc
      simp only [asSheet,Physical.southBit,pattern,dif_pos (And.intro h hc),extra,line]
      have parity : c%2 = 0 ∧ (1+c)%2 = 1 ∨ c%2 = 1 ∧ (1+c)%2 = 0 := by omega
      rcases show r = 0 ∨ r = 1 by omega with rfl|rfl <;>
        rcases parity with ⟨e,d⟩|⟨e,d⟩ <;> simp [e,d]
    rw [d]
    exact Edge.down hr hc

def reads (v : Code) (a b : MapFolding.Cell n) := levels n v (pt a) < levels n v (pt b)

theorem real_stack (n : Nat) (v : Code) : MapFolding.ValidStack (pattern n) (reads v) := by
  have ok := refine_order (m := extra (line n)) (by change 0 < 2; decide)
    (refine_order (m := line n) (by change 0 < 1; decide) (basic_valid n v))
  have inside (a : MapFolding.Cell n) : Inside (extra (extra (line n))) (pt a) :=
    ⟨a.1.isLt,a.2.isLt⟩
  refine ⟨fun _ => Nat.lt_irrefl _,fun {_ _ _} h k => Nat.lt_trans h k,?_,?_,?_⟩
  · intro a b ne
    exact Nat.lt_or_gt_of_ne fun t => ne (pt_injective (ok.unique _ _ (inside a) (inside b) t))
  · intro i
    exact ok.rises _ _ _ (visible (retained_segment (pattern n) i))
  · intro i j eq h
    have a := visible (retained_segment (pattern n) i)
    have b := visible (retained_segment (pattern n) j)
    dsimp only [desc] at a b
    rw [eq] at a
    exact h.elim (ok.pages _ _ _ _ _ a b) (ok.pages _ _ _ _ _ b a)

end ThreeRows.Marks
