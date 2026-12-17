import Prophet58.Labels

/-! A virtual rule continues to count successes after its last legal
selection. R records live cutoffs and S records all later cutoffs.
One constant conditional mean suffices on any exhausted branch. -/
namespace Prophet58.Virtual
noncomputable section
open Set

def node (p : ℝ) (R T : Functional) : Functional :=
  fun f => f p + mix p (R f) (T f)

def blend (p : ℝ) (R T : Functional) : Functional :=
  fun f => mix p (R f) (T f)

def point (n : ℕ) (p : ℝ) : Functional := fun f => n * f p

inductive Plan : ℕ → ℕ → Functional → Functional → Prop where
  | empty (k : ℕ) : Plan 0 k 0 0
  | past (n : ℕ) (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : Plan n 0 0 (point n p)
  | step {n j : ℕ} {R S T U : Functional} (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1)
      (left : Plan n j R S) (right : Plan n (j+1) T U) :
      Plan (n+1) (j+1) (node p R T) (blend p S U)

/-- A positive linear functional on functions restricted to [0,1]. -/
structure Mass (A : Functional) : Prop where
  nonneg : ∀ f, (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) → 0 ≤ A f
  add : ∀ f g, A (fun x => f x + g x) = A f + A g
  scale : ∀ c f, A (fun x => c * f x) = c * A f

variable {A B R S : Functional} {n j : ℕ} {p : ℝ}

theorem zero_mass : Mass 0 := by
  constructor
  · intro f _; exact le_rfl
  · intros; simp
  · intros; simp

theorem point_mass (n : ℕ) (hp : p ∈ Icc (0:ℝ) 1) : Mass (point n p) := by
  constructor
  · intro f h; exact mul_nonneg (Nat.cast_nonneg _) (h _ hp)
  · intros; simp only [point,mul_add]
  · intros; unfold point; ring

theorem blend_mass (hp : p ∈ Icc (0:ℝ) 1) (a : Mass A) (b : Mass B) :
    Mass (blend p A B) := by
  constructor
  · intro f h
    exact add_nonneg (mul_nonneg hp.1 (a.nonneg f h))
      (mul_nonneg (sub_nonneg.mpr hp.2) (b.nonneg f h))
  · intro f g
    simp only [blend,a.add,b.add,mix_add]
  · intro c f
    simp only [blend,a.scale,b.scale,mix]
    ring

theorem node_mass (hp : p ∈ Icc (0:ℝ) 1) (a : Mass A) (b : Mass B) :
    Mass (node p A B) := by
  constructor
  · intro f h
    exact add_nonneg (h _ hp) ((blend_mass hp a b).nonneg f h)
  · intro f g
    simp only [node,a.add,b.add,mix]
    ring
  · intro c f
    simp only [node,a.scale,b.scale,mix]
    ring

theorem total_mass (a : Mass A) (b : Mass B) : Mass (A+B) := by
  constructor
  · intro f h; exact add_nonneg (a.nonneg f h) (b.nonneg f h)
  · intro f g; simp only [Pi.add_apply,a.add,b.add]; ring
  · intro c f; simp only [Pi.add_apply,a.scale,b.scale]; ring

theorem Plan.mass (h : Plan n j R S) : Mass R ∧ Mass S := by
  induction h with
  | empty => exact ⟨zero_mass,zero_mass⟩
  | past _ _ hp => exact ⟨zero_mass,point_mass _ hp⟩
  | step p hp _ _ l r =>
    exact ⟨node_mass hp l.1 r.1,blend_mass hp l.2 r.2⟩

theorem Plan.length (h : Plan n j R S) : (R+S) (fun _ => 1) = n := by
  induction h with
  | empty => simp
  | past => simp [point]
  | step p hp _ _ l r =>
    simp only [Pi.add_apply] at l r
    simp only [Pi.add_apply,node,blend,add_assoc,← mix_add,l,r,Nat.cast_add,Nat.cast_one]
    unfold mix
    ring

theorem Mass.sub (a : Mass A) (f g : ℝ → ℝ) :
    A (fun x => f x - g x) = A f - A g := by
  simp only [show (fun x => f x - g x) = (fun x => f x + (-1)*g x) by
    funext x;ring, a.add,a.scale]
  ring

theorem Mass.const (a : Mass A) (c : ℝ) : A (fun _ => c) = c*A (fun _ => 1) := by
  simpa only [mul_one] using a.scale c (fun _ => 1)

theorem Mass.mono (a : Mass A) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ g x) : A f ≤ A g := by
  have u := a.nonneg (fun x => g x - f x) (fun x hx => sub_nonneg.mpr (h _ hx))
  rwa [a.sub,sub_nonneg] at u

theorem Plan.uniform (n j : ℕ) (hp : p ∈ Icc (0:ℝ) 1) (hj : n ≤ j) :
    Plan n j (point n p) 0 := by
  induction n generalizing j with
  | zero =>
    rw [show point 0 p = 0 by ext f; simp [point]]
    exact empty _
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      have e : point (n+1) p = node p (point n p) (point n p) := by
        funext f; simp only [point,node,mix,Nat.cast_succ];ring
      have z : blend p 0 0 = 0 := by funext f; simp [blend,mix]
      rw [e,← z]
      exact step p hp (ih j (by omega)) (ih (j+1) (by omega))

end
end Prophet58.Virtual
