import Comparison.RaceLine

/-! Moving a pass boundary by a fractional amount is legitimate in
the linear test. A segment needs only two tests. When a unit step
crosses a join, interpolate the steps on either side of the join. -/
namespace Prophet58.Race
noncomputable section
open Set
set_option maxHeartbeats 5200000
set_option maxRecDepth 6200

def TestAt (m : ℕ) (b : ℝ) (F A B : ℝ → ℝ) :=
  ∀ u ∈ Ioo (0:ℝ) 1, ∀ Y S Q : ℝ, 0 ≤ Q → 0 ≤ S → Q ≤ Y → Y+S ≤ 1 →
    S*(1-u)=Q*u →
    B (Y+S) - A Y + S*(b+1-(m+2)) ≤ Y*F u ∧
    ∀ x ∈ Icc (0:ℝ) 1,
      x*Q*(B (Y+S)-A Y) + S*(A (Y-Q)-A Y) + S*Q*((b+1)*x-b-x^(m+2)) ≤
        Q*(x*Y+S)*F u

variable {m : ℕ} {b c t a r s v : ℝ} {F A B C D : ℝ → ℝ}

def between (t u v : ℝ) := (1-t)*u+t*v
def blend (t : ℝ) (A B : ℝ → ℝ) := fun x => between t (A x) (B x)

theorem TestAt.combine (l : TestAt m b F A B) (u : TestAt m c F C D)
    (h : t ∈ Icc (0:ℝ) 1) :
    TestAt m (between t b c) F (blend t A C) (blend t B D) := by
  intro p hp Y S Q q z w k g
  obtain ⟨fa,sa⟩ := l p hp _ _ _ q z w k g
  obtain ⟨fb,sb⟩ := u p hp _ _ _ q z w k g
  have e := sub_nonneg.mpr h.2
  constructor
  · unfold blend between
    linarith only [mul_le_mul_of_nonneg_left fa e,mul_le_mul_of_nonneg_left fb h.1]
  intro x hx
  unfold blend between
  linarith only [mul_le_mul_of_nonneg_left (sa x hx) e,mul_le_mul_of_nonneg_left (sb x hx) h.1]

/-- An affine function of time, with an arbitrary profile in space. -/
def Piece (A : ℝ → ℝ → ℝ) (a b : ℝ) :=
  ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) 1,
    A (between t u v) = blend t (A u) (A v)

variable {W : ℝ → ℝ → ℝ}

def Holds (m : ℕ) (F : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (a b : ℝ) :=
  ∀ x ∈ Icc a (b-1), TestAt m x F (W x) (W (x+1))

theorem Piece.suffices (l : a+1 ≤ b) (e : Piece W a b)
    (left : TestAt m a F (W a) (W (a+1)))
    (right : TestAt m (b-1) F (W (b-1)) (W b)) :
    Holds m F W a b := by
  intro x hx
  obtain ⟨hl,hu⟩ := hx
  rcases l.eq_or_lt with h|h
  · rw [show x=a by linarith only [h,hl,hu]]
    exact left
  let t := (x-a)/(b-1-a)
  have d : 0 < b-1-a := by linarith only [h]
  have e₀ : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hl) d.le,
    (div_le_one d).mpr (by linarith only [hu])⟩
  have ea : between t a (b-1) = x := by
    unfold t between
    field_simp
    ring
  have eb : between t (a+1) b = x+1 := by
    unfold between at ea ⊢
    linarith only [ea]
  have p := e a ⟨le_rfl,by linarith⟩ (b-1) ⟨by linarith,by linarith⟩ t e₀
  have q := e (a+1) ⟨by linarith,l⟩ b ⟨by linarith,le_rfl⟩ t e₀
  have r := left.combine right e₀
  rw [← p,← q,ea,eb] at r
  exact r

theorem Holds.join (l : Holds m F W a b) (u : Holds m F W b c)
    (ab : a+1 ≤ b) (bc : b+1 ≤ c) (e : Piece W (b-1) b) (g : Piece W b (b+1)) :
    Holds m F W a c := by
  intro x hx
  rcases le_total x (b-1) with lo|lo
  · exact l x ⟨hx.1,lo⟩
  rcases le_total b x with hi|hi
  · exact u x ⟨hi,hx.2⟩
  let t := x-(b-1)
  have v : t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr lo,by unfold t;linarith only [hi]⟩
  have w := l (b-1) ⟨by linarith,le_rfl⟩
  rw [sub_add_cancel] at w
  have z := w.combine (u b ⟨le_rfl,by linarith⟩) v
  have p := e (b-1) ⟨le_rfl,by linarith⟩ b ⟨by linarith,le_rfl⟩ t v
  have q := g b ⟨le_rfl,by linarith⟩ (b+1) ⟨by linarith,le_rfl⟩ t v
  rw [← p,← q,show between t (b-1) b=x by unfold t between;ring,
      show between t b (b+1)=x+1 by unfold t between;ring] at z
  exact z

theorem Holds.finish (h : Holds m F W 0 ((m:ℝ)+2))
    (f : Charge F) (z : ∀ b : ℕ, b < m+2 → 0 ≤ W b 0) (l : 0 ≤ W ((m:ℝ)+2) 1)
    {C : ℝ} (u : ∀ x ∈ Icc (0:ℝ) 1, W 0 x ≤ C) :
    Test m F (fun b => W b) C := by
  refine ⟨f,z,by simpa using l,by simpa using u,?_⟩
  intro b hb
  apply linear_iff.mpr
  have e : (b:ℝ) ≤ m+1 := by exact_mod_cast (show b ≤ m+1 by omega)
  have d := h b ⟨by positivity,by linarith only [e]⟩
  change LinearStep m b F (W b) (W (↑(b+1:ℕ)))
  rw [Nat.cast_succ]
  exact d

#print axioms Piece.suffices
#print axioms Holds.join
#print axioms Holds.finish
end
end Prophet58.Race
