import Generic.Sampling

/-!
# A frame by sampling a polynomial family of directions
-/

namespace AJT.Weights.Path
open Finset Polynomial
noncomputable section

variable {K A D : Type} [Field K] [Fintype K] [Fintype A] [Fintype D] [DecidableEq D]
  {n r : ℕ}

def Balanced (C : K → ℝ) (l : A → K) (u : A → D → ℝ) (b : K) : Prop :=
  ∃ w : A → ℝ, ∃ v : A → D → ℝ, (∀ a, 0 < w a) ∧ Same l u v ∧
    ∀ i j t, ∑ a, w a * v a i * v a j * C (l a * b + t) = 0

def Dual (u : A → D → ℝ) : Prop :=
  ∃ v : A → D → ℝ, ∀ i j, ∑ a, v a i * u a j = if i = j then 1 else 0

private def original (j : Fin (r+n)) : ℝ := j.val

private def focus (i : Fin r) : Fin (r+n) :=
  ⟨(Fintype.equivFin (Fin r) i).val, by
    have h := (Fintype.equivFin (Fin r) i).isLt
    have e := Fintype.card_fin r
    omega⟩

private lemma orig_focus (i : Fin r) :
    original (r := r) (n := n) (focus i) = node i := rfl

omit [Fintype D] in
lemma lift_dual (u : A → D → ℝ[X]) (full : ∀ x, Dual (evalDir u x)) :
    Dual (fun z : Fin (r+n) × A => lifted (r := r) u (original (r:=r) (n:=n) z.1) z.2) := by
  unfold Dual at full
  choose h hprop using full
  let v (z : Fin (r+n) × A) (i : D × Fin r) : ℝ :=
    if z.1 = focus (n:=n) i.2 then h (node i.2) z.2 i.1 else 0
  refine ⟨v,?_⟩
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [Fintype.sum_prod_type, sum_eq_single (focus (n := n) k)]
  · simp only [v,if_true,lifted,orig_focus,lag_at]
    have eq := hprop (node k) i j
    unfold evalDir at eq
    by_cases e : l = k
    · subst l
      simpa using eq
    · simp [e,Ne.symm e]
  · intro x _ hn
    apply sum_eq_zero
    intro a _
    simp [v,hn]
  · simp

omit [DecidableEq D] [Fintype K] [Fintype D] in
private lemma sum_sample (w : Fin (r+n) → A → ℝ) (v : Fin (r+n) → A → D → ℝ)
    (C : K → ℝ) (l : A → K) (b : K) (x : Fin (r+n) → ℝ)
    (zero : ∀ k i j t, ∑ a, w k a * v k a i * v k a j * C (l a * b + t) = 0)
    (i j : D × Fin r) (t : K) :
    (∑ z : Fin (r+n) × A, w z.1 z.2 * expand (v z.1) (x z.1) z.2 i *
      expand (v z.1) (x z.1) z.2 j * C (l z.2 * b + t)) = 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro k _
  have mul := congrArg (fun y => y * ((lag i.2).eval (x k) * (lag j.2).eval (x k)))
    (zero k i.1 j.1 t)
  dsimp only at mul
  rw [sum_mul, zero_mul] at mul
  rw [← mul]
  apply Fintype.sum_congr
  intro a
  unfold expand
  ring

theorem make_frame (hr : 0 < r) (C : K → ℝ) (mean : ∑ t, C t = 0)
    (unit : C 0 = 1) (l : A → K) (u : A → D → ℝ[X])
    (hu : ∀ a i, (u a i).natDegree ≤ n) (dual : ∀ t, Dual (evalDir u t))
    (ok : ∀ b : K, b ≠ 0 → ∃ x : Fin (r+n) → ℝ, Function.Injective x ∧
      ∀ i, Balanced C l (evalDir u (x i)) b) :
    Nonempty (Frame K (Fin (r+n) × A) (D × Fin r)) := by
  let orig := original (r := r) (n := n)
  have inj : Function.Injective orig := by
    intro i j e
    apply Fin.ext
    exact Nat.cast_injective (by exact e : (i.val : ℝ) = j.val)
  obtain ⟨v,hv⟩ := lift_dual (n := n) (r := r) u dual
  refine ⟨⟨C,mean,unit,fun z => l z.2,fun z => lifted u (orig z.1) z.2,v,hv,?_⟩⟩
  intro b hb
  obtain ⟨x,hx,good⟩ := ok b hb
  unfold Balanced at good
  choose w d pos same zero using good
  refine ⟨fun z => w z.1 z.2, fun z => expand (d z.1) (x z.1) z.2, fun z => pos _ _,
    ?_,sum_sample w d C l b x zero⟩
  intro f c
  constructor
  · intro h
    obtain ⟨⟨j,a⟩,ha,ne⟩ := samples l u hu hr orig x hx f c h
    obtain ⟨a',ha',ne'⟩ := (compose l _ _ (same j) (x j) f c).mp ⟨a,ha,ne⟩
    exact ⟨(j,a'),ha',ne'⟩
  · rintro ⟨⟨j,a⟩,ha,ne⟩
    obtain ⟨a',ha',ne'⟩ := (compose l _ _ (same j) (x j) f c).mpr ⟨a,ha,ne⟩
    exact samples l u hu hr x orig inj f c ⟨(j,a'),ha',ne'⟩

#print axioms make_frame
end
end AJT.Weights.Path
