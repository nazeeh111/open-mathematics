import PowerWeight

/-!
Interpolation on a downward-closed part of the Boolean cube. A nonzero
value of a polynomial of weighted degree d persists on some input
of weight at most d obtained by clearing coordinates.
-/

namespace UniversalInvolutionGroup.PC.Power

variable {I X : Type} {w : I → Nat} {d : Nat}

abbrev readVar (i : I) (x : I → Bool) := x i
abbrev Form (w : I → Nat) := Polynomial readVar w

theorem Polynomial.pull {v : I → X → Bool} {f : X → Bool} (pf : Polynomial v w d f)
    (a : (I → Bool) → X) (h : ∀ i, Form w (w i) (fun x => v i (a x))) :
    Form w d (fun x => f (a x)) := by
  induction pf with
  | zero => exact .zero _
  | one => exact .one
  | var i => exact h i
  | xor _ _ p q => exact .xor p q
  | prod _ _ p q => exact .prod p q
  | lift _ hd p => exact .lift p hd

variable [DecidableEq I]

def put (x : I → Bool) (i : I) (b : Bool) (j : I) := if j = i then b else x j

def changeBit (i : I) (f : (I → Bool) → Bool) (x : I → Bool) :=
  f (put x i true) ^^ f (put x i false)

variable {f g : (I → Bool) → Bool}

theorem Form.restrict (hf : Form w d f) (i : I) (b : Bool) :
    Form w d (fun x => f (put x i b)) := by
  apply hf.pull (fun x => put x i b)
  intro j
  by_cases e : j = i
  · subst j
    simp only [readVar, put, if_true]
    cases b
    · exact .zero _
    · exact .lift .one (Nat.zero_le _)
  · simp only [readVar, put, if_neg e]
    exact .var j

private theorem diff_mul (i : I) (f g : (I → Bool) → Bool) :
    changeBit i (fun x => f x && g x) =
      (fun x => (changeBit i f x && g (put x i true)) ^^
        (f (put x i false) && changeBit i g x)) := by
  funext x
  simp only [changeBit]
  cases f (put x i true) <;> cases f (put x i false) <;>
    cases g (put x i true) <;> cases g (put x i false) <;> rfl

theorem Form.lower (hf : Form w d f) (i : I) :
    Form w (d - w i) (changeBit i f) ∧
      (d < w i → ∀ x, changeBit i f x = false) := by
  induction hf with
  | zero => exact ⟨.zero _, fun _ _ => rfl⟩
  | one => exact ⟨.zero _, fun _ _ => rfl⟩
  | var j =>
    by_cases e : j = i
    · subst j
      have he : changeBit i (readVar i) = fun _ => true := by
        funext x
        simp [changeBit, put, readVar]
      rw [he, Nat.sub_self]
      exact ⟨.one, fun h => (Nat.lt_irrefl _ h).elim⟩
    · have he : changeBit i (readVar j) = fun _ => false := by
        funext x
        simp [changeBit, put, readVar, e]
      rw [he]
      exact ⟨.zero _, fun _ _ => rfl⟩
  | @xor a b t _ _ ha hb =>
    have he : changeBit i (fun x => a x ^^ b x) =
        fun x => changeBit i a x ^^ changeBit i b x := by
      funext x
      simp only [changeBit]
      cases a (put x i true) <;> cases a (put x i false) <;>
        cases b (put x i true) <;> cases b (put x i false) <;> rfl
    rw [he]
    exact ⟨.xor ha.1 hb.1, fun h x => by simp [ha.2 h, hb.2 h]⟩
  | @prod a b t u pa pb ha hb =>
    rw [diff_mul]
    have la : Form w (t + u - w i) (fun x => changeBit i a x && b (put x i true)) := by
      by_cases h : t < w i
      · simp only [ha.2 h, Bool.false_and]; exact .zero _
      · exact .lift (.prod ha.1 (Form.restrict pb i true)) (by omega)
    have lb : Form w (t + u - w i) (fun x => a (put x i false) && changeBit i b x) := by
      by_cases h : u < w i
      · simp only [hb.2 h, Bool.and_false]; exact .zero _
      · exact .lift (.prod (Form.restrict pa i false) hb.1) (by omega)
    exact ⟨.xor la lb, fun h x => by
      simp [ha.2 (by omega : t < w i), hb.2 (by omega : u < w i)]⟩
  | @lift a t u _ le ih =>
    exact ⟨.lift ih.1 (by omega), fun h => ih.2 (by omega)⟩

def charge (w : I → Nat) (x : I → Bool) : List I → Nat
  | [] => 0
  | i :: s => (if x i then w i else 0) + charge w x s

theorem charge_put (w : I → Nat) (x : I → Bool) (i : I) (b : Bool)
    (s : List I) (h : i ∉ s) : charge w (put x i b) s = charge w x s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    simp only [List.mem_cons, not_or] at h
    rw [charge, charge, ih h.2]
    simp [put, Ne.symm h.1]

def Subinput (a b : I → Bool) := ∀ i, a i = true → b i = true

/-- Every true value has a true subinput with total coordinate
weight bounded by the degree. -/
theorem small_support (s : List I) (nd : s.Nodup) (hf : Form w d f)
    (x : I → Bool) (hx : f x = true) :
    ∃ y, Subinput y x ∧ charge w y s ≤ d ∧ f y = true := by
  induction s generalizing x d f with
  | nil => exact ⟨x, fun _ => id, Nat.zero_le d, hx⟩
  | cons i s ih =>
    obtain ⟨ni, ns⟩ := List.nodup_cons.mp nd
    by_cases h0 : f (put x i false) = true
    · obtain ⟨y, sub, hle, hy⟩ := ih ns hf _ h0
      have hi : y i = false := by
        cases hyi : y i
        · rfl
        · simpa [put] using sub i hyi
      refine ⟨y, ?_, by simpa [charge, hi] using hle, hy⟩
      intro j hj
      by_cases e : j = i
      · subst j; simp [hi] at hj
      · simpa [put, e] using sub j hj
    have edit : put x i (x i) = x := by
      funext j
      by_cases e : j = i <;> simp [put, e]
    have xi : x i = true := by
      cases hxi : x i
      · rw [hxi] at edit
        exact (h0 (edit.symm ▸ hx)).elim
      · rfl
    rw [xi] at edit
    have hd : changeBit i f x = true := by
      simp [changeBit, edit, Bool.eq_false_iff.mpr h0, hx]
    have lo := Form.lower hf i
    have wi : w i ≤ d := by
      apply Nat.le_of_not_lt
      intro h
      simp [lo.2 (by omega : d < w i) x] at hd
    obtain ⟨y, sub, hle, hy⟩ := ih ns lo.1 x hd
    have ex : ∃ b, f (put y i b) = true := by
      by_cases h : f (put y i true) = true
      · exact ⟨true, h⟩
      · refine ⟨false, ?_⟩
        simpa [changeBit, Bool.eq_false_iff.mpr h] using hy
    obtain ⟨b, hb⟩ := ex
    refine ⟨put y i b, ?_, ?_, hb⟩
    · intro j hj
      by_cases e : j = i
      · exact e.symm ▸ xi
      · exact sub j (by simpa [put,e] using hj)
    · rw [charge, charge_put w y i b s ni]
      split <;> omega

theorem sparse_interpolation {P : (I → Bool) → Prop}
    (down : ∀ x y, P x → Subinput y x → P y) (s : List I) (nd : s.Nodup)
    (hf : Form w d f) (hg : Form w d g)
    (check : ∀ x, P x → charge w x s ≤ d → f x = g x) :
    ∀ x, P x → f x = g x := by
  intro x px
  by_cases h : f x = g x
  · exact h
  have hx : (f x ^^ g x) = true := by
    cases a : f x <;> cases b : g x <;> simp [a, b] at h ⊢
  obtain ⟨y, sub, le, hy⟩ := small_support s nd (.xor hf hg) x hx
  simp [check y (down x y px sub) le] at hy

#print axioms sparse_interpolation

end UniversalInvolutionGroup.PC.Power
