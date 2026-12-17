import Prophet58.RebateTest

/-! An assembly lemma that lets distinct parts of the time grid be
checked in separate files. -/
namespace Prophet58.Rebate

def verified (t : ℕ) (a b : Slice) := ∃ e : Test, test t a b e = true

def Run (l r : ℕ) (a b : Slice) : Prop :=
  l ≤ r ∧ ∃ f : ℕ → Slice, f l = a ∧ f r = b ∧ ∀ i, l ≤ i → i < r →
    verified i (f i) (f (i+1))

theorem single {t : ℕ} {a b : Slice} (e : Test) (v : test t a b e = true) :
    Run t (t+1) a b := by
  refine ⟨by omega,fun i => if i=t then a else b,by simp,by simp,?_⟩
  intro i l r
  have : i=t := by omega
  subst i
  exact ⟨e,by simpa using v⟩

theorem join {l m r : ℕ} {a b c : Slice}
    (u : Run l m a b) (v : Run m r b c) : Run l r a c := by
  obtain ⟨u,f,fl,fm,hf⟩ := u
  obtain ⟨v,g,gm,gr,hg⟩ := v
  have eq (i : ℕ) (h : m ≤ i) : (if i ≤ m then f i else g i) = g i := by
    split
    · rw [show i=m by omega,fm,gm]
    · rfl
  refine ⟨u.trans v,fun i => if i ≤ m then f i else g i,(if_pos u).trans fl,
    (eq _ v).trans gr,?_⟩
  intro i h₁ h₂
  dsimp only
  rcases lt_or_ge i m with h|h
  · rw [if_pos h.le,if_pos (show i+1 ≤ m from h)]
    exact hf i h₁ h
  rw [eq i h,eq (i+1) (by omega)]
  exact hg i h h₂

def last : Slice → List (Slice × Test) → Slice
  | a, [] => a
  | _, (b,_) :: l => last b l

theorem chunk (l : List (Slice × Test)) {t : ℕ} {a : Slice}
    (h : check t a l = true) :
    Run t (t+l.length) a (last a l) := by
  induction l generalizing t a with
  | nil =>
    refine ⟨by simp,fun _ => a,rfl,rfl,?_⟩
    simp
    intro i hil hir
    omega
  | cons v l ih =>
    obtain ⟨b,e⟩ := v
    rw [check,Bool.and_eq_true] at h
    rw [List.length_cons,show t+(l.length+1)=t+1+l.length by omega,last]
    exact join (single e h.1) (ih h.2)

def Certified : Prop :=
  ∃ a b, initial a = true ∧ Run 0 B a b ∧ finalPoint b = true

end Prophet58.Rebate
