import Std

/- A natural-number potential for the two ends of the descent.
   The parameter s need only be an upper bound for the square root of m. -/
namespace Avoidance

def score (m s x : Nat) := min x s + 2*s - 2*m / max s x

private theorem cost_bound {m s : Nat} (ps : 0 < s) (root : m ≤ s*s) (x : Nat) :
    2*m / max s x ≤ 2*s := by
  apply Nat.le_trans (Nat.div_le_div_left (Nat.le_max_left s x) ps)
  have u := Nat.div_mul_le_self (2*m) s
  apply Nat.le_of_mul_le_mul_right _ ps
  rw [Nat.mul_assoc]
  omega

theorem score_le (m s x : Nat) : score m s x ≤ 3*s := by
  unfold score
  apply Nat.le_trans (Nat.sub_le ..)
  omega

theorem score_mono {m s : Nat} (ps : 0 < s)
    {x y : Nat} (le : x ≤ y) : score m s x ≤ score m s y := by
  have h := Nat.div_le_div_left (a:=2*m)
    (show max s x ≤ max s y by omega) (by omega)
  unfold score
  omega

theorem score_strict {m s x y : Nat} (ps : 0 < s) (root : m ≤ s*s)
    (lt : x < y) (ym : y ≤ m) (gain : x*x ≤ m*(y-x)) :
    score m s x < score m s y := by
  have bx := cost_bound ps root x
  have by' := cost_bound ps root y
  by_cases small : x < s
  · have h := Nat.div_le_div_left (a:=2*m)
      (show max s x ≤ max s y by omega) (by omega)
    unfold score
    omega
  have xp : 0 < x := by omega
  have yp : 0 < y := by omega
  have key : 2*m/y + 1 ≤ 2*m/x := by
    apply (Nat.le_div_iff_mul_le xp).mpr
    apply Nat.le_of_mul_le_mul_right _ yp
    have a := Nat.mul_le_mul_right x (Nat.div_mul_le_self (2*m) y)
    rw [Nat.mul_right_comm] at a
    have b : x*y ≤ 2*m*(y-x) := by
      have h : (y-x)*x ≤ (y-x)*m := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_comm (y-x) m] at h
      have e : x*y = x*x+(y-x)*x := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega), Nat.mul_comm]
      rw [Nat.mul_assoc]; omega
    have e : 2*m*y = 2*m*x + 2*m*(y-x) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    rw [Nat.add_one_mul, Nat.add_mul]
    omega
  have he : max s x = x := by omega
  have hf : max s y = y := by omega
  rw [he] at bx
  rw [hf] at by'
  unfold score
  rw [he,hf]
  omega

def budget (m s h b : Nat) := score m s b + 3*s - score m s (h-b)

theorem budget_lt {m s h b d : Nat} (ps : 0 < s) (root : m ≤ s*s)
    (hm : h ≤ m) (bh : b < h) (db : d < b) (gain : b*(h-b) ≤ m*(b-d)) :
    budget m s h d < budget m s h b := by
  have u := score_le m s (h-d)
  have v := score_le m s (h-b)
  have hu := score_mono (m:=m) ps (Nat.le_of_lt db)
  have hv := score_mono (m:=m) ps (show h-b ≤ h-d by omega)
  unfold budget
  by_cases small : b ≤ h-b
  · have g : d*d ≤ m*(b-d) :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt db) (show d ≤ h-b by omega)) gain
    have t := score_strict ps root db (by omega) g
    omega
  · have g : (h-b)*(h-b) ≤ m*((h-d)-(h-b)) := by
      rw [show h-d-(h-b) = b-d by omega]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) gain
    have t := score_strict ps root (show h-b < h-d by omega) (by omega) g
    omega

/-- A descent on the chosen trajectory suffices. The state can include both a
    word and an image. The quantity 'size' is the number still reaching q. -/
theorem finish {X : Type} {m s h L : Nat} (ps : 0 < s) (root : m ≤ s*s)
    (hm : h ≤ m) (size cost : X → Nat)
    (advance : ∀ x, 0 < size x → size x < h →
      ∃ y, cost y ≤ cost x + L ∧ size y < size x ∧
        size x * (h - size x) ≤ m * (size x - size y))
    (x : X) (init : size x < h) :
    ∃ y, size y = 0 ∧ cost y ≤ cost x + 6*s*L := by
  suffices aux : ∀ k, ∀ a : X, size a < h → budget m s h (size a) ≤ k →
      ∃ y, size y = 0 ∧ cost y ≤ cost a + k*L by
    exact aux (6*s) x init (by unfold budget; have := score_le m s (size x); omega)
  intro k
  induction k with
  | zero =>
    intro a ha hk
    by_cases h0 : size a = 0
    · exact ⟨a,h0,by simp⟩
    obtain ⟨y,_,lt,g⟩ := advance a (by omega) ha
    have := budget_lt ps root hm ha lt g
    omega
  | succ k ih =>
    intro a ha hk
    by_cases h0 : size a = 0
    · exact ⟨a,h0,by omega⟩
    obtain ⟨y,cy,lt,g⟩ := advance a (by omega) ha
    have := budget_lt ps root hm ha lt g
    obtain ⟨z,hz,cz⟩ := ih y (by omega) (by omega)
    exact ⟨z,hz,by rw [Nat.succ_mul]; omega⟩

/-- The requested quadratic decrement, for c = 1/C, needs only 3s steps. -/
theorem adaptive {X : Type} {m s L : Nat} (ps : 0 < s) (root : m ≤ s*s)
    (size cost : X → Nat)
    (advance : ∀ x, 0 < size x → size x ≤ m →
      ∃ y, cost y ≤ cost x + L ∧ size y < size x ∧
        size x * size x ≤ m * (size x - size y))
    (x : X) (init : size x ≤ m) :
    ∃ y, size y = 0 ∧ cost y ≤ cost x + 3*s*L := by
  suffices aux : ∀ k, ∀ a : X, size a ≤ m → score m s (size a) ≤ k →
      ∃ y, size y = 0 ∧ cost y ≤ cost a + k*L by
    exact aux (3*s) x init (score_le ..)
  intro k
  induction k with
  | zero =>
    intro a ha hk
    by_cases h0 : size a = 0
    · exact ⟨a,h0,by simp⟩
    obtain ⟨y,_,lt,g⟩ := advance a (by omega) ha
    have := score_strict ps root lt ha (Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.le_of_lt lt)) g)
    omega
  | succ k ih =>
    intro a ha hk
    by_cases h0 : size a = 0
    · exact ⟨a,h0,by omega⟩
    obtain ⟨y,cy,lt,g⟩ := advance a (by omega) ha
    have := score_strict ps root lt ha (Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.le_of_lt lt)) g)
    obtain ⟨z,hz,cz⟩ := ih y (by omega) (by omega)
    exact ⟨z,hz,by rw [Nat.succ_mul]; omega⟩

end Avoidance
