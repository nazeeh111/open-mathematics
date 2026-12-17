import Layer

/-!
Finite implications used for the marked construction. The existence and
score of the scheduled family are hypotheses here. This file proves
conversion to an ordinary code and the floor and power comparisons
independently of the array evaluators.
-/
namespace C7.Marked
open Seven Seven.Template
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000

def base : Nat := 10^30
def earlier : Nat := 3258849407268533348890148094957
def improved : Nat := 3258849410260000000000000000000

def smallest (a d : Nat) : Nat := a^d / base^d + 1

theorem floor_cut (a d : Nat) : Above a base (smallest a d) d := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<base))).mp
  exact Nat.lt_succ_self _

theorem restrict {m d a : Nat} (h : Code m d) (gap : Above a base m d) :
    Code (smallest a d) d := by
  have enough : smallest a d ≤ m :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<base))).mpr gap
  obtain ⟨f,good⟩ := h
  refine ⟨fun i => f (Fin.castLE enough i),?_⟩
  intro i j ne
  apply good
  intro eq
  apply ne
  exact Fin.ext (congrArg (fun x : Fin m => x.val) eq)

theorem separates {newCut : Nat} (atLeast : improved ≤ newCut)
    {e : Nat} (he : 100 ≤ e) : earlier^e + base^e < newCut^e := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_left atLeast _)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le he
  clear he
  induction s with
  | zero => decide +kernel
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    apply Nat.lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<improved))
    rw [Nat.add_mul]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (by decide : earlier ≤ improved))
      (Nat.mul_le_mul_left _ (by decide : base ≤ improved))

theorem old_upper {newCut : Nat} (atLeast : improved ≤ newCut)
    {e : Nat} (he : 100 ≤ e) : smallest earlier e * base^e < newCut^e := by
  apply Nat.lt_of_le_of_lt _ (separates atLeast he)
  rw [smallest,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem cross_powers {newCut e d : Nat} (atLeast : improved ≤ newCut)
    (he : 100 ≤ e) (hd : 0 < d) :
    Beats (smallest newCut d) d (smallest earlier e) e := by
  exact compare_rates (by omega) (by omega) (floor_cut _ _) (old_upper atLeast he)

/-- One grid unit of improvement is enough above 3 at any length at
least 100. This statement also applies to subsequent rational cuts. -/
theorem grid_separation {a b e : Nat} (ha : 3*base ≤ a) (hab : a < b)
    (he : 100 ≤ e) : a^e + base^e < b^e := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le he
  clear he
  induction n with
  | zero =>
    have h : base^100 < (3*base)^99 := by decide +kernel
    calc
      _ < a^100 + a^99 := Nat.add_lt_add_left
        (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_left ha _)) _
      _ = a^99*(a+1) := by rw [Nat.mul_add,Nat.mul_one,← Nat.pow_succ]
      _ ≤ b^99*b := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt hab) 99) hab
      _ = _ := (Nat.pow_succ _ _).symm
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    apply Nat.lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by omega : 0<b))
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem grid_compare {a b d e : Nat} (ha : 3*base ≤ a) (hab : a < b)
    (he : 100 ≤ e) (hd : 0 < d) :
    Beats (smallest b d) d (smallest a e) e := by
  apply compare_rates (by omega) (by omega) (floor_cut _ _)
  apply Nat.lt_of_le_of_lt _ (grid_separation ha hab he)
  rw [smallest,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem from_weight {s : Rows} {d a : Nat}
    (ok : good d s) (short : ∀ u ∈ s, free u < d) (ha : base ≤ a)
    (win : (a^5)^d < score (a^5) (base^5) s) : BelowCapacity a base := by
  let X : Book := [[0]]
  have hx : Valid 1 X := by simp [Valid, X]
  let f := population s d 1 short
  have start : ∀ n, n < d → f n = 1^n := fun _ hn => population_base hn
  have step : ∀ n, f (d+n) = total s n f := population_step
  have hb : 0<base := by decide
  have a5 : 0<a^5 := Nat.pow_pos (Nat.lt_of_lt_of_le hb ha)
  let R := (a^5)^d
  let L := (d+1)*R
  let E := (L+d)*R
  have pos : 0<R := Nat.pow_pos a5
  have lp : 0<L := Nat.mul_pos (by omega) pos
  have ep : 0<E := Nat.mul_pos (by omega) pos
  have upper : 1*base^5 ≤ a^5 := by
    rw [Nat.one_mul]
    exact Nat.pow_le_pow_left ha _
  have init : (L+d)*R ≤ E*(1*base^5)^d :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hb)))
  have grow : (L+d)*R ≤ L*score (a^5) (base^5) s := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left L (Nat.succ_le_of_lt win))
    rw [Nat.mul_succ,Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right R (by omega : d≤d+1)) _
  obtain ⟨Y,hy,sy⟩ := construct hx rfl ok short start step E
  refine ⟨hb,5*E,f E,Nat.mul_pos (by decide) ep,fromDistance (encoder hy sy),?_⟩
  rw [Nat.pow_mul a 5 E,Nat.pow_mul base 5 E]
  exact strict ok short start step (Nat.mul_pos (by decide) (Nat.pow_pos hb)) upper lp init grow

theorem margin :
    50253264297796087237891694001 - 50247635211093175541084148036
      = (5629086702911696807545965 : Nat) ∧
    10^5 < (5629086702911696807545965 : Nat) := by decide +kernel

end C7.Marked
