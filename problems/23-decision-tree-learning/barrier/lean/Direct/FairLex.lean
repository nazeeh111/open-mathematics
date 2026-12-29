import Direct.FairRead

/-!
A comparison against a specified integer. Check a word only for
equality. If that test fails, finding just this word decides the
entire comparison. No other word must be found.
-/
open UniformBarrier
noncomputable section
namespace Direct.Read
set_option maxHeartbeats 1400000

def join (B : ℕ) : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m+1, x => x 0 * B^m + join B m (fun j => x j.succ)

variable {m B : ℕ}

theorem span {x : Fin m → ℕ} (_p : 0 < B) (h : ∀ i, x i < B) :
    join B m x < B^m := by
  induction m with
  | zero => simp [join]
  | succ m ih =>
    have a := ih (x := fun j => x j.succ) (fun j => h _)
    have b := Nat.mul_le_mul_right (B^m) (show x 0 + 1 ≤ B from h 0)
    rw [add_mul,one_mul] at b
    rw [join,pow_succ']
    omega

theorem digit_lt {a b p q r : ℕ} (lt : a < b) (low : p < r) :
    a*r+p < b*r+q := by
  have h := Nat.mul_le_mul_right r (show a+1 ≤ b from lt)
  rw [add_mul,one_mul] at h
  omega

theorem unique {x y : Fin m → ℕ} (p : 0 < B)
    (h : ∀ i, x i < B) (h' : ∀ i, y i < B)
    (same : join B m x = join B m y) : x = y := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    rw [join,join] at same
    have l (i : Fin m) := h i.succ
    have r (i : Fin m) := h' i.succ
    have a := span (x := fun j : Fin m => x j.succ) p l
    have b := span (x := fun j : Fin m => y j.succ) p r
    have eq : x 0 = y 0 := by
      rcases lt_trichotomy (x 0) (y 0) with ha|ha|ha
      · exact (ne_of_lt (digit_lt ha a) same).elim
      · exact ha
      exact (ne_of_lt (digit_lt ha b) same.symm).elim
    rw [eq] at same
    have tail := ih (x := fun j => x j.succ) (y := fun j => y j.succ)
      l r (Nat.add_left_cancel same)
    funext i
    exact Fin.cases eq (fun j => congrFun tail j) i

theorem head_decides {a p r : ℕ} (t : ℕ) (h : p < r) :
    (if a = t / r then decide (t % r < p) else decide (t / r < a)) =
      decide (t < a*r+p) := by
  have e : t/r*r + t%r = t := by rw [mul_comm,Nat.div_add_mod]
  have b : t%r < r := Nat.mod_lt t (by omega)
  rcases lt_trichotomy a (t / r) with ha | ha | ha
  · have x := digit_lt (q := t%r) ha h
    simp [ha.ne,not_lt_of_ge ha.le,show ¬ t < a*r+p by omega]
  · rw [if_pos ha,ha]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have x := digit_lt (q := p) ha b
  simp [ha.ne',ha,show t < a*r+p by omega]

variable {I : Type} {c d : ℕ} {digits : Input I → Fin m → ℕ}

theorem lex (p : 0 < B) (h : ∀ x i, digits x i < B)
    (matchOne : ∀ i t, Can I (fun x => decide (digits x i = t)) c)
    (findOne : ∀ i, Can I (fun x => digits x i) d) (t : ℕ) :
    Can I (fun x => decide (t < join B m (digits x))) (m*c+d) := by
  induction m generalizing t with
  | zero =>
    simp only [join]
    exact Can.const _ _
  | succ m ih =>
    let D := B^m
    let y := fun x (j : Fin m) => digits x j.succ
    have tail := ih (digits := y) (fun x i => h x i.succ)
      (fun i => matchOne i.succ) (fun i => findOne i.succ) (t%D)
    let f (b : Bool) (x : Input I) :=
      if b then decide (t%D < join B m (y x)) else decide (t/D < digits x 0)
    have next (b : Bool) : Can I (f b) (m*c+d) := by
      cases b
      · exact ((findOne 0).map (fun a => decide (t/D < a))).pad (by omega)
      exact tail
    have a := Can.bind (v := f) (matchOne 0 (t/D)) next
    rw [show (m+1)*c+d = c+(m*c+d) by ring]
    convert a using 1
    funext x
    have r := span (x := y x) p (fun j => h x j.succ)
    simp only [join,f,decide_eq_true_eq]
    exact (head_decides (a := digits x 0) t r).symm

theorem same_join (p : 0 < B) (h : ∀ x i, digits x i < B)
    (matchOne : ∀ i t, Can I (fun x => decide (digits x i = t)) c) (t : ℕ) :
    Can I (fun x => decide (join B m (digits x) = t)) (m*c) := by
  by_cases ht : ∃ y, join B m (digits y) = t
  · obtain ⟨y,rfl⟩ := ht
    have r := Can.batch (fun x i => decide (digits x i = digits y i)) (k := c)
      (fun i => matchOne i _)
    convert r.map (fun z => decide (∀ i, z i = true)) using 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun e => congrFun (unique p (h x) (h y) e),
      fun e => congrArg (join B m) (funext e)⟩
  have e (x) : join B m (digits x) ≠ t := fun he => ht ⟨x,he⟩
  simp only [e,decide_false]
  exact Can.const _ _

end Direct.Read
